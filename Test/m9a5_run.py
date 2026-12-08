#!/usr/bin/env python3
"""Milestone 9, stage 9a-5 (M9_PLAN 6.7): selection breadth. Steps 3 and 4 (step 1's sweep is Test/m9a5_sweep.py).

  python3 Test/m9a5_run.py keys                     step 3: the five selections of every spec of groups B, F and R
                                                    in each of its settings with rewrite, and of lib_named's two specs
                                                    (eval_run keys9a5, before trimming), eval/m9a5/selection/keys.jsonl
  python3 Test/m9a5_run.py invariant                step 3: strict ⊆ typed ⊆ untyped ⊆ reach ⊆ liberal by key, on the
                                                    selected and the built keys; exit 15 on a violation or an internal
                                                    error (eval/m9a5/selection/INVARIANT.md)
  python3 Test/m9a5_run.py qualify                  step 3: the 7 recorded proofs of the 5 goals against each version's
                                                    rules before trimming (eval/m9a5/selection/qualify.json)
  python3 Test/m9a5_run.py qualify-runs             step 3: one run, at 10 GB, of each goal that fails the check for a
                                                    version, with that version, in the setting of its proof
  python3 Test/m9a5_run.py sizes [--publish]        step 3: countOnly sizes at N = 5 for groups F and R with each version
                                                    (rwtrimcasesmid{typed,untyped,reach}), 10 GB, eval/m9a5/sizes_N5/
  python3 Test/m9a5_run.py choose                   step 3: the choice by 6.7's rule (eval/m9a5/selection/CHOICE.md);
                                                    exit 15 if no version qualifies
  python3 Test/m9a5_run.py runs pilot|full [--publish]
                                                    step 4: strict_B, strict_R (the same-machine baseline), then mid_B,
                                                    mid_R (the chosen version), 10 GB, milestone 7's limits
  python3 Test/m9a5_run.py project                  eval/m9a5/pilot/PROJECTION.md from the pilot's times
  python3 Test/m9a5_run.py check                    every stop rule again, against the final strict results
  python3 Test/m9a5_run.py status                   eval/m9a5/STATUS.md

The parts of step 4 (run directories eval/m9a5/runs/<name>/), with milestone 7's limits (solver 20 s, N loop 120 s,
watchdog 300 s, P = 1, N from 1 to 10) and the 10 GB cap (decisions 2 and 3):
  strict_B   group B, 9b's B_all setting (cases, iffEq, rewrite, rewriteTrim), 40 runs
  strict_R   group R, 9b's R setting (the same flags), 400 runs
  mid_B      strict_B's specs and setting with rewriteMiddle (the chosen version), 40 runs
  mid_R      strict_R's with rewriteMiddle, 400 runs
The stop rules (SOLVE_BY_SAT_EVAL_M9A5, exit 14; Test/eval_driver.py m9a5_stop) are on in every part; a mid run's
reference is the same spec's strict run on this machine, so the strict parts run first.
"""
import json, os, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "Test"))
from m9a2_run import capped_loop, load  # noqa: E402
from eval_driver import m9a5_stop  # noqa: E402

EXE = os.path.join(ROOT, ".lake/build/bin/eval_run")
OUT = os.path.join(ROOT, "eval", "m9a5")
SEL = os.path.join(OUT, "selection")
B9 = os.path.join(ROOT, "eval", "m9b")
BM = os.path.join(ROOT, "eval", "m9bm")
BASE = "nodeBounds,exclusivePairs,rewriteTrim"
RW = BASE + ",iffEq,rewrite"
RWC = BASE + ",iffEq,rewrite,cases"
A3C = "nodeBounds,exclusivePairs,iffEq,rewrite,cases"
CAP, WATCHDOG, PILOT, CHUNK = 10000, 300, 5, 20
VERSIONS = ["typed", "untyped", "reach"]
VARIANTS = ["strict"] + VERSIONS + ["liberal"]
VFLAG = {"typed": "middleTyped", "untyped": "middleUntyped", "reach": "middleReach"}
# (group, spec file, flags): every setting with rewrite that groups B, F and R ran in (9b), and lib_named's
KEY_PAIRS = [("B", "eval/m9b/specs_B.jsonl", RW), ("B", "eval/m9b/specs_B.jsonl", RWC),
             ("F", "eval/m9b/specs_F.jsonl", RW), ("F", "eval/m9b/specs_F.jsonl", RWC),
             ("R", "eval/m9b/specs_R.jsonl", RW), ("R", "eval/m9b/specs_R.jsonl", RWC),
             ("named", "eval/m9bm/runs/lib_named/specs_full.jsonl", A3C)]
# the 7 recorded proofs of the 5 goals only the liberal variant proved (9b-m), and the flags of their runs (without
# rewriteLiberal; trimming does not rename rules, so the names are those of the untrimmed compilation)
PROOFS = [("lib_B", "bench:list_mem_singleton"), ("lib_B", "bench:order_ge_or_lt_of_le"),
          ("lib_R", "main:A/Int.le_of_add_le_add_left"), ("lib_R", "main:A/Int.lt_add_of_sub_left_lt"),
          ("lib_R", "main:B/Option.choice_eq_some/9"),
          ("lib_named", "main:B/Option.choice_eq_some/9"), ("lib_named", "main:A/Int.le_of_add_le_add_left")]
PROOF_FLAGS = {"lib_B": RWC, "lib_R": RWC, "lib_named": A3C}
GOALS = ["list_mem_singleton", "order_ge_or_lt_of_le", "A/Int.le_of_add_le_add_left", "A/Int.lt_add_of_sub_left_lt",
         "B/Option.choice_eq_some/9"]
SIZE_SETTINGS = ["rwtrimcasesmidtyped", "rwtrimcasesmiduntyped", "rwtrimcasesmidreach"]


def goal_of(key):
    return key.split(":", 1)[1]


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


# ---------------------------------------------------------------- step 3

def keys():
    res = os.path.join(SEL, "keys.jsonl")
    os.makedirs(SEL, exist_ok=True)
    open(res, "a").close()
    for _, specs, flags in KEY_PAIRS:
        p = subprocess.run([EXE, "keys9a5", os.path.join(ROOT, specs), res, flags], cwd=ROOT)
        if p.returncode:
            print(f"keys9a5 {specs} {flags}: exit {p.returncode}")
            return p.returncode
    print(f"keys: {len(load(res))} records")
    return 0


def key_records():
    return {r["key"]: r for r in load(os.path.join(SEL, "keys.jsonl"))}


def invariant():
    recs = key_records()
    lines = ["# 9a-5: the invariant (M9_PLAN 6.7, step 3)", "",
             "strict ⊆ `typed` ⊆ `untyped` ⊆ `reach` ⊆ liberal (fixed), by key, before trimming, for every spec of groups "
             "B, F and R in each of its settings with rewrite (9b), and lib_named's two specs; on the keys selected "
             "(substitution and congruence) and on the keys of the rules built (the equality core included).", "",
             "| group | flags | specs | compiled (all five) | violations (selected) | violations (built) |",
             "| --- | --- | ---: | ---: | ---: | ---: |"]
    bad, ies = [], []
    for group, specs, flags in KEY_PAIRS:
        sp = load(os.path.join(ROOT, specs))
        ok = vs = vb = 0
        for s in sp:
            r = recs.get(f"{s['key']}|{flags}")
            if r is None:
                bad.append(f"{s['key']}|{flags}: no record")
                continue
            st = {v: r[v]["status"] for v in VARIANTS}
            for v in VARIANTS:
                if st[v] == "internal_error":
                    ies.append(f"{r['key']} ({v}): {r[v]['reason'][:300]}")
            if any(x != "ok" for x in st.values()):
                if len(set(st.values())) > 1:
                    bad.append(f"{r['key']}: compiled in some variants only: {st}")
                continue
            ok += 1
            for field in ("selected", "built"):
                sets = [set(r[v][field]) for v in VARIANTS]
                for i in range(len(VARIANTS) - 1):
                    if not sets[i] <= sets[i + 1]:
                        miss = sorted(sets[i] - sets[i + 1])
                        bad.append(f"{r['key']} ({field}): {VARIANTS[i]} ⊄ {VARIANTS[i + 1]}: {miss[:3]}")
                        if field == "selected":
                            vs += 1
                        else:
                            vb += 1
        lines.append(f"| {group} | `{flags}` | {len(sp)} | {ok} | {vs} | {vb} |")
    lines += ["", f"Internal errors: {len(ies)}. Violations and other failures: {len(bad)}.", ""]
    lines += [f"- INTERNAL ERROR {x}" for x in ies] + [f"- VIOLATION {x}" for x in bad]
    open(os.path.join(SEL, "INVARIANT.md"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 15 if bad or ies else 0


def proof_record(part, key):
    for r in load(os.path.join(BM, "runs", part, "results.jsonl")):
        if r["key"] == key:
            return r
    return None


def qualify():
    recs = key_records()
    rows = []
    for part, key in PROOFS:
        run = proof_record(part, key)
        assert run and run["outcome"] == "proved", (part, key)
        kr = recs[f"{key}|{PROOF_FLAGS[part]}"]
        names = kr["liberal"]["names"]
        used = []
        for n in run["rules_used"]:
            if n not in names:
                print(f"STOP: the rule {n} of {part} {key} is not among the liberal compilation's rules")
                return 15
            if names[n] not in used:
                used.append(names[n])
        row = {"part": part, "key": key, "goal": goal_of(key), "N": run["N"], "flags": PROOF_FLAGS[part],
               "rules_used": run["rules_used"], "keys_used": used, "missing": {}}
        for v in VARIANTS:
            row["missing"][v] = [k for k in used if k not in set(kr[v]["built"])]
        rows.append(row)
    jdump(os.path.join(SEL, "qualify.json"), rows)
    for row in rows:
        print(f"{row['part']} {row['goal']} N {row['N']}: " +
              ", ".join(f"{v} {'ok' if not row['missing'][v] else 'missing ' + str(len(row['missing'][v]))}" for v in VARIANTS))
    return 0


def qualify_status():
    """Per (goal, version): 'check' (a proof's rules are all there), 'run' (failed the check, proved by its run at or
    below the liberal proof's N), 'no' (failed both), or 'pending' (failed the check, no run yet)."""
    rows = load(os.path.join(SEL, "qualify.json"))
    qruns = {r["key"]: r for r in load(os.path.join(SEL, "qualify_runs", "results.jsonl"))} \
        if os.path.exists(os.path.join(SEL, "qualify_runs", "results.jsonl")) else {}
    out = {}
    for g in GOALS:
        mine = [r for r in rows if r["goal"] == g]
        for v in VERSIONS:
            if any(not r["missing"][v] for r in mine):
                out[(g, v)] = "check"
                continue
            q = qruns.get(qrun_key(g, v))
            if q is None:
                out[(g, v)] = "pending"
            else:
                nlib = min(r["N"] for r in mine)
                out[(g, v)] = "run" if q.get("outcome") == "proved" and q["N"] <= nlib else "no"
    return out


def qrun_key(goal, v):
    return f"{v}:{goal}"


def qualify_runs():
    """One run of each goal that fails the check for a version: with that version, in the setting of its first
    recorded proof (lib_B or lib_R, before lib_named), at 10 GB."""
    rows = load(os.path.join(SEL, "qualify.json"))
    st = qualify_status()
    d = os.path.join(SEL, "qualify_runs")
    os.makedirs(d, exist_ok=True)
    for v in VERSIONS:
        todo = [g for g in GOALS if st[(g, v)] == "pending"]
        if not todo:
            continue
        specs = []
        flags = None
        for g in todo:
            r = [x for x in rows if x["goal"] == g][0]
            sp = [s for s in load(os.path.join(BM, "runs", r["part"], "specs_full.jsonl")) if s["key"] == r["key"]][0]
            specs.append(dict(sp, key=qrun_key(g, v), orig_key=sp["key"]))
            flags = r["flags"]
            assert all(PROOF_FLAGS[x["part"]] == flags for x in rows if x["goal"] in todo), "one setting per version"
        path = os.path.join(d, f"specs_{v}.jsonl")
        jdump(path, specs)
        env = dict(os.environ, SOLVE_BY_SAT_EVAL_FLAGS=f"{flags},rewriteMiddle,{VFLAG[v]}")
        for x in ("SOLVE_BY_SAT_EVAL_COMPARE", "SOLVE_BY_SAT_EVAL_M9A3", "SOLVE_BY_SAT_EVAL_M9A4", "SOLVE_BY_SAT_EVAL_M9B",
                  "SOLVE_BY_SAT_EVAL_M9BM"):
            env.pop(x, None)
        expect = os.path.join(d, f"expect_{v}.jsonl")
        jdump(expect, [{"key": s["key"], "mode": "strict"} for s in specs])
        env["SOLVE_BY_SAT_EVAL_M9A5"] = expect
        p = subprocess.run(["python3", os.path.join(ROOT, "Test/eval_driver.py"), "run", path, d, "--cap-mb", str(CAP),
                            "--watchdog", str(WATCHDOG), "--shard-size", "50"], cwd=ROOT, env=env)
        if p.returncode:
            return p.returncode
    return 0


def sizes(pub):
    out = os.path.join(OUT, "sizes_N5")
    os.makedirs(os.path.join(out, "chunks"), exist_ok=True)
    results, started = os.path.join(out, "results.jsonl"), os.path.join(out, "started.jsonl")
    for p in (results, started):
        open(p, "a").close()
    lines = load(os.path.join(B9, "specs_F.jsonl")) + load(os.path.join(B9, "specs_R.jsonl"))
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
            publish(f"eval/m9a5: sizes, {len(load(results))} records")
        if rc:
            print(f"sizes: STOP (exit {rc}: an internal error is a stop rule after step 1)", flush=True)
            break
    tp = os.path.join(out, "timing.json")
    old = json.load(open(tp)) if os.path.exists(tp) else {"wall_s": 0.0}
    json.dump({"wall_s": round(old["wall_s"] + time.time() - t0, 1), "specs": len(lines)}, open(tp, "w"))
    return rc


def choose():
    st = qualify_status()
    lines = ["# 9a-5: the choice of the middle variant's version (M9_PLAN 6.7, step 3)", "",
             "A goal qualifies for a version if every rule (by key, the equality core included) of one of its recorded "
             "liberal proofs is among the version's rules before trimming, for that proof's spec and setting (`check`), "
             "or, failing that, if its one run with the version is proved at or below the liberal proof's N (`run`).", "",
             "| goal | " + " | ".join(VERSIONS) + " |", "| --- | " + " | ".join("---" for _ in VERSIONS) + " |"]
    for g in GOALS:
        lines.append(f"| {g} | " + " | ".join(st[(g, v)] for v in VERSIONS) + " |")
    if any(x == "pending" for x in st.values()):
        lines += ["", "Some checks failed and their runs have not been made: run `qualify-runs` first."]
        print("\n".join(lines))
        return 2
    choice = None
    for v in VERSIONS:
        if all(st[(g, v)] in ("check", "run") for g in GOALS):
            choice = v
            break
    lines += [""]
    if choice is None:
        lines.append("**No version qualifies: stop.** Missed: " + "; ".join(
            f"{v}: " + ", ".join(g for g in GOALS if st[(g, v)] == "no") for v in VERSIONS))
    else:
        lines.append(f"**The choice: `{choice}`** (the narrowest version for which all 5 goals qualify).")
    open(os.path.join(SEL, "CHOICE.md"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 0 if choice else 15


# ---------------------------------------------------------------- step 4

def chosen():
    txt = open(os.path.join(SEL, "CHOICE.md")).read()
    for v in VERSIONS:
        if f"**The choice: `{v}`**" in txt:
            return v
    raise SystemExit("no choice recorded (eval/m9a5/selection/CHOICE.md)")


def parts():
    """(name, specs, flags, mode)."""
    B = load(os.path.join(B9, "specs_B.jsonl"))
    R = load(os.path.join(B9, "specs_R.jsonl"))
    mid = f",rewriteMiddle,{VFLAG[chosen()]}"
    return [("strict_B", B, RWC, "strict"), ("strict_R", R, RWC, "strict"),
            ("mid_B", B, RWC + mid, "mid"), ("mid_R", R, RWC + mid, "mid")]


def strict_of(name):
    return {"mid_B": "strict_B", "mid_R": "strict_R"}.get(name)


def write_expect(name, sp, mode):
    d = os.path.join(OUT, "runs", name)
    ref = {}
    if mode == "mid":
        ref = {r["key"]: r for r in load(os.path.join(OUT, "runs", strict_of(name), "results.jsonl"))}
    path = os.path.join(d, "expect.jsonl")
    jdump(path, [dict({"key": s["key"], "mode": mode}, **({"ref": ref.get(s["key"])} if mode == "mid" else {}))
                 for s in sp])
    return path


def run_part(name, which, sp_all, flags, mode, pub):
    d = os.path.join(OUT, "runs", name)
    os.makedirs(d, exist_ok=True)
    jdump(os.path.join(d, "specs_full.jsonl"), sp_all)
    sp = pilot_of(sp_all) if which == "pilot" else sp_all
    path = os.path.join(d, f"specs_{which}.jsonl")
    jdump(path, sp)
    env = dict(os.environ, SOLVE_BY_SAT_EVAL_FLAGS=flags, SOLVE_BY_SAT_EVAL_M9A5=write_expect(name, sp_all, mode))
    for v in ("SOLVE_BY_SAT_EVAL_COMPARE", "SOLVE_BY_SAT_EVAL_M9A3", "SOLVE_BY_SAT_EVAL_M9A4", "SOLVE_BY_SAT_EVAL_M9B",
              "SOLVE_BY_SAT_EVAL_M9BM"):
        env.pop(v, None)
    hook = [] if not pub else ["--after-shard", f"python3 {os.path.join(ROOT, 'Test/m9a5_run.py')} publish 'eval/m9a5: runs {name}'"]
    p = subprocess.run(["python3", os.path.join(ROOT, "Test/eval_driver.py"), "run", path, d, "--cap-mb", str(CAP),
                        "--watchdog", str(WATCHDOG), "--shard-size", "50"] + hook, cwd=ROOT, env=env)
    if pub:
        publish(f"eval/m9a5: runs {which} {name}, {len(load(os.path.join(d, 'results.jsonl')))} results" +
                (f" (exit {p.returncode})" if p.returncode else ""))
    return p.returncode


def runs(which, pub):
    for name, sp, flags, mode in parts():
        rc = run_part(name, which, sp, flags, mode, pub)
        if rc:
            print(f"m9a5 runs: {name} exited {rc}; stopping", flush=True)
            return rc
    return 0


def run_time(r):
    if "total_ms" in r:
        return r["total_ms"] / 1000
    if r.get("outcome") == "crash":
        return r.get("elapsed_s") or WATCHDOG
    return WATCHDOG


def project():
    lines = ["# 9a-5 pilot: projection of the whole stage (M9_PLAN 6.7, step 4)", "",
             "| part | pilot runs | mean s per run (a crash at its elapsed time, or 300 s) | runs in the part | projected h for the rest |",
             "| --- | ---: | ---: | ---: | ---: |"]
    tot = 0.0
    for name, sp, *_ in parts():
        d = os.path.join(OUT, "runs", name)
        res = {r["key"]: r for r in load(os.path.join(d, "results.jsonl"))}
        pil = [res[s["key"]] for s in load(os.path.join(d, "specs_pilot.jsonl")) if s["key"] in res]
        if not pil:
            lines.append(f"| {name} | 0 | | {len(sp)} | |")
            continue
        m = sum(run_time(r) for r in pil) / len(pil)
        h = m * (len(sp) - len(pil)) / 3600
        tot += h
        lines.append(f"| {name} | {len(pil)} | {m:.1f} | {len(sp)} | {h:.2f} |")
    lines += ["", f"- **Total: {tot:.1f} h** for the runs left (the bound of 6.7 is 48 h). The sizes of step 3 are done.",
              "- The driver adds a few seconds per shard (the import, about 10 s, per shard of 50)."]
    os.makedirs(os.path.join(OUT, "pilot"), exist_ok=True)
    open(os.path.join(OUT, "pilot", "PROJECTION.md"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 0


def check():
    n, stops = 0, []
    for name, sp, flags, mode in parts():
        ref = {}
        if mode == "mid":
            ref = {r["key"]: r for r in load(os.path.join(OUT, "runs", strict_of(name), "results.jsonl"))}
        for r in load(os.path.join(OUT, "runs", name, "results.jsonl")):
            n += 1
            exp = {"key": r["key"], "mode": mode}
            if mode == "mid":
                exp["ref"] = ref.get(r["key"])
            m = m9a5_stop(exp, r)
            if m:
                stops.append((name, r["key"], m))
    for s in stops:
        print(f"STOP {s[0]} {s[1]}: {s[2]}")
    print(f"9a-5 check: {n} results, {len(stops)} stops")
    return 14 if stops else 0


def status():
    lines = ["# eval/m9a5: status of stage 9a-5 (M9_PLAN 6.7)", "", f"Updated {time.strftime('%Y-%m-%d %H:%M:%S')}.", ""]
    try:
        ps = parts()
    except SystemExit:
        ps = []
    for name, sp, *_ in ps:
        d = os.path.join(OUT, "runs", name)
        rs = load(os.path.join(d, "results.jsonl")) if os.path.exists(os.path.join(d, "results.jsonl")) else []
        c = {}
        for r in rs:
            o = r.get("outcome") + (f"/{r['cause']}" if r.get("cause") else "")
            c[o] = c.get(o, 0) + 1
        lines.append(f"- {name}: {len(rs)} of {len(sp)} results" + (": " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())) if c else ""))
        stops = [x for x in load(os.path.join(d, "driver.jsonl")) if "stop" in x] if os.path.exists(os.path.join(d, "driver.jsonl")) else []
        if stops:
            lines.append("  - stops: " + "; ".join(f"{x.get('key')}: {x.get('reason', x['stop'])}" for x in stops))
    sp = os.path.join(OUT, "sizes_N5", "results.jsonl")
    if os.path.exists(sp):
        ss = load(sp)
        cc = {}
        for r in ss:
            cc[r.get("status")] = cc.get(r.get("status"), 0) + 1
        lines.append(f"- sizes_N5: {len(ss)} records: " + ", ".join(f"{k} {v}" for k, v in sorted(cc.items())))
    open(os.path.join(OUT, "STATUS.md"), "w").write("\n".join(lines) + "\n")


def publish(msg):
    """Commit eval/m9a5 (only) and push m9; a busy index is retried, and a failure is reported, never fatal."""
    status()
    for _ in range(10):
        a = subprocess.run(["git", "add", "eval/m9a5"], cwd=ROOT, capture_output=True, text=True)
        if a.returncode == 0:
            if subprocess.run(["git", "diff", "--cached", "--quiet", "--", "eval/m9a5"], cwd=ROOT).returncode == 0:
                return
            c = subprocess.run(["git", "commit", "-q", "-m", msg + "\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
                                "--", "eval/m9a5"], cwd=ROOT, capture_output=True, text=True)
            if c.returncode == 0:
                subprocess.run(["git", "push", "-q", "origin", "m9"], cwd=ROOT, capture_output=True)
                return
        time.sleep(30)
    print(f"publish failed: {msg}", flush=True)


def main(a):
    pub = "--publish" in a
    a = [x for x in a if x != "--publish"]
    simple = {"keys": keys, "invariant": invariant, "qualify": qualify, "qualify-runs": qualify_runs,
              "choose": choose, "project": project, "check": check}
    if len(a) == 1 and a[0] in simple:
        return simple[a[0]]()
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
