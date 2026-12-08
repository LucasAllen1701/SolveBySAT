#!/usr/bin/env python3
"""Milestone 9, stage 9b-m (M9_PLAN 6.6): calibration on the new test machine, the memory reruns, and the liberal
variant. Measurement only: nothing in SolveBySat/ changes.

  python3 Test/m9bm_run.py setup                        the specs and expect files of every part (eval/m9bm/)
  python3 Test/m9bm_run.py runs calib|pilot|full [--publish]
                                                        calib: the calibration runs (2.5 GB cap); pilot: 5 runs of each
                                                        part of the memory reruns and the liberal variant; full: the
                                                        rest, memory reruns first (10 GB cap)
  python3 Test/m9bm_run.py sizes check|pilot|full [--publish]
                                                        countOnly sizes at N = 5 (eval_run sizes9a): check, 9b's two
                                                        settings on 20 fixed specs; pilot/full, rwtrimcaseslib on F and R
  python3 Test/m9bm_run.py project                      eval/m9bm/pilot/PROJECTION.md from the pilot's times
  python3 Test/m9bm_run.py check                        every stop rule again, against the final references
  python3 Test/m9bm_run.py status                       eval/m9bm/STATUS.md

The parts (run directories eval/m9bm/runs/<name>/), each with 9b's flags (Test/m9b_run.py) and milestone 7's limits
(solver 20 s, N loop 120 s, watchdog 300 s, P = 1, N from 1 to 10):
  calib_B     group B, B_all's setting (40 runs), 2.5 GB
  calib_R     the first 50 specs of group R in file order, R's setting, 2.5 GB
  mem_<run>   every 9b run of <run> (B_off, B_cases, B_rw, B_all, F, R) whose outcome was crash with cause oom, with
              its own spec and setting, 10 GB, one run per shard (so the slice's peak, peaks.jsonl, is the run's);
              together one part (eval/m9bm/specs_mem.jsonl), whose pilot is 5 runs sampled from the whole list
  lib_B       group B, B_all's setting and rewriteLiberal (40 runs), 10 GB
  lib_R       group R, R's setting and rewriteLiberal (400 runs), 10 GB
  lib_named   B/Option.choice_eq_some/9 and A/Int.le_of_add_le_add_left, 9a-3's spec and setting with cases and
              rewriteLiberal, 10 GB
The stop rules (SOLVE_BY_SAT_EVAL_M9BM, exit 13; Test/eval_driver.py m9bm_stop) are on in every part, and 9b's
(SOLVE_BY_SAT_EVAL_M9B, exit 12) in every part but lib_named, whose goals are not 9b's. A lib run's reference is strict
selection's result for the same spec: 9b's, or its memory rerun's where 9b crashed (lib_named: 9a-3's, without cases).
"""
import json, os, statistics, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "Test"))
from m9a2_run import capped_loop, load  # noqa: E402
from eval_driver import m9bm_stop  # noqa: E402

EXE = os.path.join(ROOT, ".lake/build/bin/eval_run")
OUT = os.path.join(ROOT, "eval", "m9bm")
B9 = os.path.join(ROOT, "eval", "m9b")
BASE = "nodeBounds,exclusivePairs,rewriteTrim"
SET9B = {"B_off": ("B", BASE), "B_cases": ("B", BASE + ",cases"), "B_rw": ("B", BASE + ",iffEq,rewrite"),
         "B_all": ("B", BASE + ",iffEq,rewrite,cases"), "F": ("F", BASE + ",iffEq,rewrite,cases"),
         "R": ("R", BASE + ",iffEq,rewrite,cases")}
MEM_RUNS = ["B_off", "B_cases", "B_rw", "B_all", "F", "R"]
NAMED = ["main:B/Option.choice_eq_some/9", "main:A/Int.le_of_add_le_add_left"]
FLAGS_9A3 = "nodeBounds,exclusivePairs,iffEq,rewrite"
CAP_OLD, CAP_NEW, WATCHDOG = 2500, 10000, 300
PILOT = 5
CHUNK = 20
CALIB_R = 50


def jdump(path, rows):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        for r in rows:
            f.write(json.dumps(r, sort_keys=True) + "\n")


def res9b(run):
    return {r["key"]: r for r in load(os.path.join(B9, "runs", run, "results.jsonl"))}


def specs9b(group):
    return load(os.path.join(B9, f"specs_{group}.jsonl"))


def mem_specs(run):
    """9b's specs of `run` whose outcome was crash with cause oom, in spec order."""
    rs = res9b(run)
    return [s for s in specs9b(SET9B[run][0]) if rs.get(s["key"], {}).get("outcome") == "crash"
            and rs[s["key"]].get("cause") == "oom"]


def named_specs():
    sp = {s["key"]: s for s in load(os.path.join(ROOT, "eval", "m9a3", "specs.jsonl"))}
    return [sp[k] for k in NAMED]


def strict_ref(run, key):
    """Strict selection's result for `key` in 9b's run `run`: 9b's, or its memory rerun's where 9b crashed (oom) and the
    rerun has a result."""
    r = res9b(run).get(key)
    if r and r.get("outcome") == "crash" and r.get("cause") == "oom":
        m = {x["key"]: x for x in load(os.path.join(OUT, "runs", f"mem_{run}", "results.jsonl"))}.get(key)
        if m:
            return m
    return r


def parts():
    """(name, specs, flags, cap, shard size, mode, reference function, 9b's stop rules on)."""
    ps = [("calib_B", specs9b("B"), SET9B["B_all"][1], CAP_OLD, 50, "calib", lambda k: res9b("B_all").get(k), True),
          ("calib_R", specs9b("R")[:CALIB_R], SET9B["R"][1], CAP_OLD, 50, "calib", lambda k: res9b("R").get(k), True)]
    for run in MEM_RUNS:
        ps.append((f"mem_{run}", mem_specs(run), SET9B[run][1], CAP_NEW, 1, "mem",
                   (lambda run: lambda k: res9b(run).get(k))(run), True))
    ps += [("lib_B", specs9b("B"), SET9B["B_all"][1] + ",rewriteLiberal", CAP_NEW, 50, "lib",
            lambda k: strict_ref("B_all", k), True),
           ("lib_R", specs9b("R"), SET9B["R"][1] + ",rewriteLiberal", CAP_NEW, 50, "lib",
            lambda k: strict_ref("R", k), True),
           ("lib_named", named_specs(), FLAGS_9A3 + ",cases,rewriteLiberal", CAP_NEW, 50, "lib",
            lambda k: {r["key"]: r for r in load(os.path.join(ROOT, "eval", "m9a3", "runs", "results.jsonl"))}.get(k),
            False)]
    return ps


def pilot_of(sp):
    """5 runs of a part: a systematic sample (every len/5-th spec from the first), or all if fewer."""
    if len(sp) <= PILOT:
        return list(sp)
    k = len(sp) // PILOT
    return sp[::k][:PILOT]


def write_expect(name, sp, mode, ref):
    path = os.path.join(OUT, "runs", name, "expect.jsonl")
    jdump(path, [{"key": s["key"], "mode": mode, "ref": ref(s["key"])} for s in sp])
    return path


def setup():
    rows, lines = [], ["# 9b-m: the specs (M9_PLAN 6.6)", ""]
    for run in MEM_RUNS:
        sp = mem_specs(run)
        rows += [{"run": run, "group": SET9B[run][0], "flags": SET9B[run][1], "spec": s} for s in sp]
        lines.append(f"- memory reruns, {run}: {len(sp)}")
    lines.append(f"- memory reruns, total: {len(rows)}")
    jdump(os.path.join(OUT, "specs_mem.jsonl"), rows)
    # the memory reruns are one part of 5 pilot runs: a systematic sample of the 117 in order, each in its run's part
    mem_pilot = {(x["run"], x["spec"]["key"]) for x in pilot_of(rows)}
    for name, sp, flags, cap, ss, mode, ref, _ in parts():
        d = os.path.join(OUT, "runs", name)
        jdump(os.path.join(d, "specs_full.jsonl"), sp)
        if name.startswith("mem_"):
            jdump(os.path.join(d, "specs_pilot.jsonl"), [s for s in sp if (name[4:], s["key"]) in mem_pilot])
        elif not name.startswith("calib"):
            jdump(os.path.join(d, "specs_pilot.jsonl"), pilot_of(sp))
        write_expect(name, sp, mode, ref)
        lines.append(f"- part {name}: {len(sp)} specs, flags {flags}, cap {cap} MB, shard size {ss}, mode {mode}")
    open(os.path.join(OUT, "setup.txt"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 0


def run_part(name, which, flags, cap, ss, mode, ref, m9b_on, pub):
    d = os.path.join(OUT, "runs", name)
    path = os.path.join(d, f"specs_{which}.jsonl")
    sp = load(path)
    if not sp:
        return 0
    write_expect(name, load(os.path.join(d, "specs_full.jsonl")), mode, ref)   # references as they now stand
    env = dict(os.environ, SOLVE_BY_SAT_EVAL_FLAGS=flags, SOLVE_BY_SAT_EVAL_M9BM=os.path.join(d, "expect.jsonl"))
    for v in ("SOLVE_BY_SAT_EVAL_COMPARE", "SOLVE_BY_SAT_EVAL_M9A3", "SOLVE_BY_SAT_EVAL_M9A4", "SOLVE_BY_SAT_EVAL_M9B"):
        env.pop(v, None)
    if m9b_on:
        env["SOLVE_BY_SAT_EVAL_M9B"] = os.path.join(B9, "expect.jsonl")
    hook = [] if not pub else ["--after-shard", f"python3 {os.path.join(ROOT, 'Test/m9bm_run.py')} publish 'eval/m9bm: runs {name}'"]
    p = subprocess.run(["python3", os.path.join(ROOT, "Test/eval_driver.py"), "run", path, d, "--cap-mb", str(cap),
                        "--watchdog", str(WATCHDOG), "--shard-size", str(ss)] + hook, cwd=ROOT, env=env)
    if pub:
        publish(f"eval/m9bm: runs {which} {name}, {len(load(os.path.join(d, 'results.jsonl')))} results" +
                (f" (exit {p.returncode})" if p.returncode else ""))
    return p.returncode


def runs(which, pub):
    for name, sp, flags, cap, ss, mode, ref, m9b_on in parts():
        if (which == "calib") != name.startswith("calib"):
            continue
        rc = run_part(name, "full" if which == "calib" else which, flags, cap, ss, mode, ref, m9b_on, pub)
        if rc:
            print(f"m9bm runs: {name} exited {rc}; stopping", flush=True)
            return rc
    return 0


SIZE_TIMING = ("encode_ms", "forest_ms", "hwm_mb")
IE_LIMIT = 0.10


def sizes(which, pub):
    if which == "check":
        out = os.path.join(OUT, "sizes_check")
        lines = specs9b("R")[:10] + specs9b("F")[:10]
        settings, cap = ["rwtrim", "rwtrimcases"], CAP_OLD
    else:
        out = os.path.join(OUT, "sizes_N5")
        lines = specs9b("F") + specs9b("R")
        if which == "pilot":
            lines = pilot_of(specs9b("F")) + pilot_of(specs9b("R"))
        settings, cap = ["rwtrimcaseslib"], CAP_NEW
    os.makedirs(os.path.join(out, "chunks"), exist_ok=True)
    results, started = os.path.join(out, "results.jsonl"), os.path.join(out, "started.jsonl")
    for p in (results, started):
        open(p, "a").close()
    t0 = time.time()
    rc = 0
    env_cap = os.environ.get("CAP_MB")
    os.environ["CAP_MB"] = str(cap)
    try:
        for i in range(0, len(lines), CHUNK):
            part = lines[i:i + CHUNK]
            want = [f"{s['key']}|{st}" for s in part for st in settings]
            if all(w in {r["key"] for r in load(results)} for w in want):
                continue
            cs = os.path.join(out, "chunks", f"{which}_{i // CHUNK:03d}.jsonl")
            jdump(cs, part)
            while True:
                ie0 = sum(1 for r in load(results) if r.get("status") == "internal_error")
                rc, _ = capped_loop([EXE, "sizes9a", cs, results, started, "5", ",".join(settings)], results, started,
                                    want, f"sizes chunk {which} {i // CHUNK}")
                # owner, 1 December 2026 (PROMPT_m9bm_fix): an internal error is recorded (sizes9a writes its record,
                # then exits 3) and the run goes on; none is skipped or retried. More than 10% of the liberal sizes
                # specs with one stops it.
                ie = sum(1 for r in load(results) if r.get("status") == "internal_error")
                if rc == 3 and ie > ie0:
                    print(f"sizes: internal error recorded ({ie} so far); continuing", flush=True)
                    if which != "check" and ie > IE_LIMIT * len(specs9b("F") + specs9b("R")):
                        print(f"sizes: STOP: {ie} internal errors, over {IE_LIMIT:.0%} of the liberal sizes specs",
                              flush=True)
                        break
                    continue
                break
            if pub:
                publish(f"eval/m9bm: sizes {which}, {len(load(results))} records")
            if rc:
                break
    finally:
        if env_cap is None:
            os.environ.pop("CAP_MB", None)
        else:
            os.environ["CAP_MB"] = env_cap
    tp = os.path.join(out, f"timing_{which}.json")
    old = json.load(open(tp)) if os.path.exists(tp) else {"wall_s": 0.0}
    json.dump({"wall_s": round(old["wall_s"] + time.time() - t0, 1), "specs": len(lines)}, open(tp, "w"))
    if which == "check" and rc == 0:
        return size_check()
    return rc


def size_check():
    """The consistency check (6.6): with rewriteLiberal off, each record equals 9b's exactly, times and memory aside."""
    old = {r["key"]: r for r in load(os.path.join(B9, "sizes_N5", "results.jsonl"))}
    new = load(os.path.join(OUT, "sizes_check", "results.jsonl"))
    bad = []
    for r in new:
        o = old.get(r["key"])
        strip = lambda x: {k: v for k, v in x.items() if k not in SIZE_TIMING}
        if o is None or strip(o) != strip(r):
            bad.append(r["key"])
    msg = f"sizes check: {len(new) - len(bad)} of {len(new)} records equal 9b's (fields {', '.join(SIZE_TIMING)} aside)"
    open(os.path.join(OUT, "sizes_check", "CHECK.txt"), "w").write(msg + "\n" + "".join(f"DIFFERS {k}\n" for k in bad))
    print(msg)
    for k in bad:
        print(f"DIFFERS {k}")
    return 1 if bad or len(new) != 40 else 0


def run_time(r):
    if "total_ms" in r:
        return r["total_ms"] / 1000
    if r.get("outcome") == "crash":
        return r.get("elapsed_s") or WATCHDOG
    return WATCHDOG


def project():
    lines = ["# 9b-m pilot: projection of the full run (M9_PLAN 6.6)", "",
             "| part | pilot runs | mean s per run (a crash counted at its elapsed time, or 300 s) | runs in the full part | projected h |",
             "| --- | --- | --- | --- | --- |"]
    tot = 0.0
    groups = {}
    for name, sp, *_ in parts():
        if name.startswith("calib"):
            continue
        g = "mem (the 6 mem_ directories)" if name.startswith("mem_") else name
        d = os.path.join(OUT, "runs", name)
        res = {r["key"]: r for r in load(os.path.join(d, "results.jsonl"))}
        pil = [res[s["key"]] for s in load(os.path.join(d, "specs_pilot.jsonl")) if s["key"] in res]
        n, ts = groups.get(g, (0, []))
        groups[g] = (n + len(sp), ts + [run_time(r) for r in pil])
    for g, (n, ts) in groups.items():
        if not ts:
            lines.append(f"| {g} | 0 | | {n} | |")
            continue
        m = sum(ts) / len(ts)
        h = m * (n - len(ts)) / 3600
        tot += h
        lines.append(f"| {g} | {len(ts)} | {m:.1f} | {n} | {h:.2f} (the {n - len(ts)} left) |")
    tp = os.path.join(OUT, "sizes_N5", "timing_pilot.json")
    st = json.load(open(tp)) if os.path.exists(tp) else {"wall_s": 0.0, "specs": 1}
    per = st["wall_s"] / max(st["specs"], 1)
    nsz = len(specs9b("F")) + len(specs9b("R")) - st["specs"]
    sh = per * nsz / 3600
    lines += ["", f"- Runs: {tot:.2f} h projected (the driver adds a few seconds per shard; the memory reruns run one "
                  f"per shard, so each also pays the import, about 10 s).",
              f"- Sizes (N = 5, rwtrimcaseslib): {st['wall_s']:.0f} s for the pilot's {st['specs']} specs, {per:.1f} s per "
              f"spec, {nsz} specs left: {sh:.2f} h projected.",
              f"- **Total: {tot + sh:.1f} h** (the bound of 6.6 is about 24 h)."]
    os.makedirs(os.path.join(OUT, "pilot"), exist_ok=True)
    open(os.path.join(OUT, "pilot", "PROJECTION.md"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 0


def check():
    """Every stop rule of 6.6 again, on every result, against the references as they now stand (a lib run of the
    pilot may have run before its memory rerun)."""
    n, stops = 0, []
    for name, sp, flags, cap, ss, mode, ref, _ in parts():
        rs = load(os.path.join(OUT, "runs", name, "results.jsonl"))
        for r in rs:
            n += 1
            m = m9bm_stop({"key": r["key"], "mode": mode, "ref": ref(r["key"])}, r)
            if m:
                stops.append((name, r["key"], m))
    for s in stops:
        print(f"STOP {s[0]} {s[1]}: {s[2]}")
    print(f"9b-m check: {n} results, {len(stops)} stops")
    return 13 if stops else 0


def status():
    lines = ["# eval/m9bm: status of stage 9b-m (M9_PLAN 6.6)", "", f"Updated {time.strftime('%Y-%m-%d %H:%M:%S')}.", ""]
    for name, sp, *_ in parts():
        d = os.path.join(OUT, "runs", name)
        rs = load(os.path.join(d, "results.jsonl"))
        c = {}
        for r in rs:
            o = r.get("outcome") + (f"/{r['cause']}" if r.get("cause") else "")
            c[o] = c.get(o, 0) + 1
        lines.append(f"- {name}: {len(rs)} of {len(sp)} results" + (": " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())) if c else ""))
        stops = [x for x in load(os.path.join(d, "driver.jsonl")) if "stop" in x]
        if stops:
            lines.append("  - stops: " + "; ".join(f"{x.get('key')}: {x.get('reason', x['stop'])}" for x in stops))
        pk = [x["peak_mb"] for x in load(os.path.join(d, "peaks.jsonl")) if x.get("keys")]
        if pk and name.startswith("mem"):
            lines.append(f"  - peak memory per run: median {statistics.median(pk):.0f} MB, max {max(pk)} MB")
    for sub in ("sizes_check", "sizes_N5"):
        ss = load(os.path.join(OUT, sub, "results.jsonl"))
        if ss:
            cc = {}
            for r in ss:
                cc[r.get("status")] = cc.get(r.get("status"), 0) + 1
            lines.append(f"- {sub}: {len(ss)} records: " + ", ".join(f"{k} {v}" for k, v in sorted(cc.items())))
    open(os.path.join(OUT, "STATUS.md"), "w").write("\n".join(lines) + "\n")


def publish(msg):
    """Commit eval/m9bm (only) and push m9; a busy index is retried, and a failure is reported, never fatal."""
    status()
    for _ in range(10):
        a = subprocess.run(["git", "add", "eval/m9bm"], cwd=ROOT, capture_output=True, text=True)
        if a.returncode == 0:
            if subprocess.run(["git", "diff", "--cached", "--quiet", "--", "eval/m9bm"], cwd=ROOT).returncode == 0:
                return
            c = subprocess.run(["git", "commit", "-q", "-m", msg + "\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
                                "--", "eval/m9bm"], cwd=ROOT, capture_output=True, text=True)
            if c.returncode == 0:
                subprocess.run(["git", "push", "-q", "origin", "m9"], cwd=ROOT, capture_output=True)
                return
        time.sleep(30)
    print(f"publish failed: {msg}", flush=True)


def main(a):
    pub = "--publish" in a
    a = [x for x in a if x != "--publish"]
    if a == ["setup"]:
        return setup()
    if a[:1] == ["runs"] and a[1:] in (["calib"], ["pilot"], ["full"]):
        return runs(a[1], pub)
    if a[:1] == ["sizes"] and a[1:] in (["check"], ["pilot"], ["full"]):
        return sizes(a[1], pub)
    if a == ["project"]:
        return project()
    if a == ["check"]:
        return check()
    if a == ["status"]:
        status(); return 0
    if a[:1] == ["publish"] and len(a) == 2:
        publish(a[1]); return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
