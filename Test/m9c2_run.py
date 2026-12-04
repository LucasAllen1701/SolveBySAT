#!/usr/bin/env python3
"""Milestone 9, stage 9c-2 (M9_PLAN 6.10, "The evaluation"): the runs and the sizes. The inputs are
Test/m9c2_setup.py's. The script is 9c's (Test/m9c2_run.py) with 9c-2's parts, settings and stop rules.

  python3 Test/m9c2_run.py runs pilot|full [--publish]  the parts below, 10 GB, the limits of 6.8
  python3 Test/m9c2_run.py project                      eval/m9c2/pilot/PROJECTION.md from the pilot's times
  python3 Test/m9c2_run.py sizes [--publish]            countOnly sizes at N = 5 for groups R and F2, in 9c's setting
                                                        and in 9c-2's (rwtrimcasesind, rwtrimcasesindpf), 10 GB,
                                                        eval/m9c2/sizes_N5/
  python3 Test/m9c2_run.py check                        every stop rule again, on every result
  python3 Test/m9c2_run.py status                       eval/m9c2/STATUS.md

The parts (run directories eval/m9c2/runs/<name>/), with the limits of 6.8 (solver 20 s, N loop 120 s, watchdog
300 s, P = 1, N from 1 to 10), the 10 GB cap, and nodeBounds, exclusivePairs and rewriteTrim on in each:
  B3_off     group B3 (the third benchmark, 24 goals), every milestone 9 option off
  B3_ind     group B3, induction, inductionUsing (each goal's listed principles), inductionProofFields
  B3_rwci    group B3, iffEq, rewrite, cases, induction, inductionUsing, inductionProofFields
  F2         group F2 (9c's 139 goals), 9c's setting (iffEq, rewrite, cases, induction) with inductionProofFields and
             inductionUsing (each goal's family 2 obstacles that pass the shape test): against 9c's F2
  B2         group B2 (40), 9c's B2_rwci setting with inductionProofFields: against 9c's B2_rwci
  R          group R (400), 9c's R setting with inductionProofFields: against 9c's R
`inductionUsing` in the flags passes each spec's `using` (empty for B2 and R, which have no listed principles).
The stop rules (SOLVE_BY_SAT_EVAL_M9C2, exit 17; Test/eval_driver.py m9c2_stop) are on in every part.
"""
import json, os, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "Test"))
from m9a2_run import capped_loop, load  # noqa: E402
from eval_driver import m9c2_stop  # noqa: E402

EXE = os.path.join(ROOT, ".lake/build/bin/eval_run")
OUT = os.path.join(ROOT, "eval", "m9c2")
BASE = "nodeBounds,exclusivePairs,rewriteTrim"
RWC = BASE + ",iffEq,rewrite,cases"
CAP, WATCHDOG, PILOT, CHUNK = 10000, 300, 5, 20
PF = ",induction,inductionUsing,inductionProofFields"
SIZE_SETTINGS = ["rwtrimcasesind", "rwtrimcasesindpf"]
OTHER_STOPS = ("SOLVE_BY_SAT_EVAL_COMPARE", "SOLVE_BY_SAT_EVAL_M9A3", "SOLVE_BY_SAT_EVAL_M9A4", "SOLVE_BY_SAT_EVAL_M9B",
               "SOLVE_BY_SAT_EVAL_M9BM", "SOLVE_BY_SAT_EVAL_M9A5", "SOLVE_BY_SAT_EVAL_M9C")


def jdump(path, rows):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w") as f:
        for r in rows:
            f.write(json.dumps(r, sort_keys=True) + "\n")


def pilot_of(sp):
    """5 runs of a part: a systematic sample (every len/5-th spec from the first), or all if fewer (9b-m's rule)."""
    if len(sp) <= PILOT:
        return list(sp)
    k = len(sp) // PILOT
    return sp[::k][:PILOT]


def parts():
    """(name, group, flags)."""
    return [("B3_off", "B3", BASE), ("B3_ind", "B3", BASE + PF), ("B3_rwci", "B3", RWC + PF),
            ("F2", "F2", RWC + PF), ("B2", "B2", RWC + ",induction,inductionProofFields"),
            ("R", "R", RWC + ",induction,inductionProofFields")]


def specs_of(group):
    return load(os.path.join(OUT, f"specs_{group}.jsonl"))


def run_part(name, group, flags, which, pub):
    d = os.path.join(OUT, "runs", name)
    os.makedirs(d, exist_ok=True)
    sp_all = specs_of(group)
    jdump(os.path.join(d, "specs_full.jsonl"), sp_all)
    sp = pilot_of(sp_all) if which == "pilot" else sp_all
    path = os.path.join(d, f"specs_{which}.jsonl")
    jdump(path, sp)
    env = dict(os.environ, SOLVE_BY_SAT_EVAL_FLAGS=flags, SOLVE_BY_SAT_EVAL_M9C2=os.path.join(OUT, f"expect_{group}.jsonl"))
    for v in OTHER_STOPS:
        env.pop(v, None)
    hook = [] if not pub else ["--after-shard", f"python3 {os.path.join(ROOT, 'Test/m9c2_run.py')} publish 'eval/m9c2: runs {name}'"]
    p = subprocess.run(["python3", os.path.join(ROOT, "Test/eval_driver.py"), "run", path, d, "--cap-mb", str(CAP),
                        "--watchdog", str(WATCHDOG), "--shard-size", "50"] + hook, cwd=ROOT, env=env)
    if pub:
        publish(f"eval/m9c2: runs {which} {name}, {len(load(os.path.join(d, 'results.jsonl')))} results" +
                (f" (exit {p.returncode})" if p.returncode else ""))
    return p.returncode


def runs(which, pub):
    for name, group, flags in parts():
        rc = run_part(name, group, flags, which, pub)
        if rc:
            print(f"m9c2 runs: {name} exited {rc}; stopping", flush=True)
            return rc
    return 0


def sizes(pub):
    out = os.path.join(OUT, "sizes_N5")
    os.makedirs(os.path.join(out, "chunks"), exist_ok=True)
    results, started = os.path.join(out, "results.jsonl"), os.path.join(out, "started.jsonl")
    for p in (results, started):
        open(p, "a").close()
    lines = specs_of("R") + specs_of("F2")
    t0 = time.time()
    rc = 0
    os.environ["CAP_MB"] = str(CAP)
    for i in range(0, len(lines), CHUNK):
        part = lines[i:i + CHUNK]
        want = [f"{s['key']}|{st}" for s in part for st in SIZE_SETTINGS]
        if all(w in {r["key"] for r in load(results)} for w in want):
            continue
        cs = os.path.join(out, "chunks", f"full_{i // CHUNK:03d}.jsonl")
        jdump(cs, part)
        rc, _ = capped_loop([EXE, "sizes9a", cs, results, started, "5", ",".join(SIZE_SETTINGS)], results, started,
                            want, f"sizes chunk {i // CHUNK}")
        if pub:
            publish(f"eval/m9c2: sizes, {len(load(results))} records")
        if rc:
            print(f"sizes: STOP (exit {rc}: an internal error is a stop rule)", flush=True)
            break
    tp = os.path.join(out, "timing.json")
    old = json.load(open(tp)) if os.path.exists(tp) else {"wall_s": 0.0}
    json.dump({"wall_s": round(old["wall_s"] + time.time() - t0, 1), "specs": len(lines)}, open(tp, "w"))
    return rc


def run_time(r):
    if "total_ms" in r:
        return r["total_ms"] / 1000
    if r.get("outcome") == "crash":
        return r.get("elapsed_s") or WATCHDOG
    return WATCHDOG


def project():
    lines = ["# 9c-2 pilot: projection of the whole stage (M9_PLAN 6.10)", "",
             "| part | pilot runs | mean s per run (a crash at its elapsed time, or 300 s) | runs in the part | projected h for the rest |",
             "| --- | ---: | ---: | ---: | ---: |"]
    tot = 0.0
    for name, group, _ in parts():
        d = os.path.join(OUT, "runs", name)
        n = len(specs_of(group))
        res = {r["key"]: r for r in load(os.path.join(d, "results.jsonl"))} if os.path.exists(os.path.join(d, "results.jsonl")) else {}
        pil = [res[s["key"]] for s in load(os.path.join(d, "specs_pilot.jsonl")) if s["key"] in res] \
            if os.path.exists(os.path.join(d, "specs_pilot.jsonl")) else []
        if not pil:
            lines.append(f"| {name} | 0 | | {n} | |")
            continue
        m = sum(run_time(r) for r in pil) / len(pil)
        h = m * (n - len(pil)) / 3600
        tot += h
        lines.append(f"| {name} | {len(pil)} | {m:.1f} | {n} | {h:.2f} |")
    lines += ["", f"- **Total: {tot:.1f} h** for the runs left (the bound of 6.10 is 48 h), plus the sizes "
              f"({len(specs_of('R')) + len(specs_of('F2'))} specs in 2 settings at N = 5).",
              "- The driver adds a few seconds per shard (the import, about 10 s, per shard of 50)."]
    os.makedirs(os.path.join(OUT, "pilot"), exist_ok=True)
    open(os.path.join(OUT, "pilot", "PROJECTION.md"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 0


def check():
    n, stops = 0, []
    for name, group, _ in parts():
        exp = {e["key"]: e for e in load(os.path.join(OUT, f"expect_{group}.jsonl"))}
        p = os.path.join(OUT, "runs", name, "results.jsonl")
        for r in load(p) if os.path.exists(p) else []:
            n += 1
            m = m9c2_stop(exp.get(r["key"]), r)
            if m:
                stops.append((name, r["key"], m))
    sp = os.path.join(OUT, "sizes_N5", "results.jsonl")
    for r in load(sp) if os.path.exists(sp) else []:
        n += 1
        if r.get("status") not in ("ok", None) and "internal" in str(r.get("reason", "")):
            stops.append(("sizes_N5", r["key"], f"an internal error: {str(r.get('reason'))[:200]}"))
    for s in stops:
        print(f"STOP {s[0]} {s[1]}: {s[2]}")
    print(f"9c-2 check: {n} records, {len(stops)} stops")
    return 17 if stops else 0


def status():
    lines = ["# eval/m9c2: status of stage 9c-2 (M9_PLAN 6.10)", "", f"Updated {time.strftime('%Y-%m-%d %H:%M:%S')}.", ""]
    for name, group, _ in parts():
        d = os.path.join(OUT, "runs", name)
        rs = load(os.path.join(d, "results.jsonl")) if os.path.exists(os.path.join(d, "results.jsonl")) else []
        c = {}
        for r in rs:
            o = r.get("outcome") + (f"/{r['cause']}" if r.get("cause") else "")
            c[o] = c.get(o, 0) + 1
        lines.append(f"- {name}: {len(rs)} of {len(specs_of(group))} results" +
                     (": " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())) if c else ""))
        stops = [x for x in load(os.path.join(d, "driver.jsonl")) if "stop" in x] \
            if os.path.exists(os.path.join(d, "driver.jsonl")) else []
        if stops:
            lines.append("  - stops: " + "; ".join(f"{x.get('key')}: {x.get('reason', x['stop'])}" for x in stops))
    sp = os.path.join(OUT, "sizes_N5", "results.jsonl")
    if os.path.exists(sp):
        ss = load(sp)
        cc = {}
        for r in ss:
            cc[r.get("status")] = cc.get(r.get("status"), 0) + 1
        lines.append(f"- sizes_N5: {len(ss)} of {2 * (len(specs_of('R')) + len(specs_of('F2')))} records: " +
                     ", ".join(f"{k} {v}" for k, v in sorted(cc.items())))
    open(os.path.join(OUT, "STATUS.md"), "w").write("\n".join(lines) + "\n")


def publish(msg):
    """Commit eval/m9c2 (only) and push m9; a busy index is retried, and a failure is reported, never fatal."""
    status()
    for _ in range(10):
        a = subprocess.run(["git", "add", "eval/m9c2"], cwd=ROOT, capture_output=True, text=True)
        if a.returncode == 0:
            if subprocess.run(["git", "diff", "--cached", "--quiet", "--", "eval/m9c2"], cwd=ROOT).returncode == 0:
                return
            c = subprocess.run(["git", "commit", "-q", "-m", msg + "\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
                                "--", "eval/m9c2"], cwd=ROOT, capture_output=True, text=True)
            if c.returncode == 0:
                subprocess.run(["git", "push", "-q", "origin", "m9"], cwd=ROOT, capture_output=True)
                return
        time.sleep(30)
    print(f"publish failed: {msg}", flush=True)


def main(a):
    pub = "--publish" in a
    a = [x for x in a if x != "--publish"]
    if a == ["project"]:
        return project()
    if a == ["check"]:
        return check()
    if a == ["sizes"]:
        return sizes(pub)
    if a[:1] == ["runs"] and a[1:] in (["pilot"], ["full"]):
        return runs(a[1], pub)
    if a == ["status"]:
        status(); return 0
    if a[:1] == ["publish"] and len(a) == 2:
        publish(a[1]); return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
