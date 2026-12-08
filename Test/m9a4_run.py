#!/usr/bin/env python3
"""Milestone 9a-4 (M9_PLAN 6.3): the measurement, its check against 9a-3, the decision rule, and the rerun.

  python3 Test/m9a4_run.py sizes            countOnly sizes at N = 5 of 9a-3's 400 specs, rewriteTrim off and on
  python3 Test/m9a4_run.py check            the off sizes equal 9a-3's sizes_N5 at every spec; the decision rule
                                            (eval/m9a4/decision.json)
  python3 Test/m9a4_run.py runs pilot|full  the rerun (only if the decision rule says so) into eval/m9a4/runs/
  python3 Test/m9a4_run.py project          eval/m9a4/pilot/PROJECTION.md from the pilot's times

The sizes are `eval_run sizes9a` in settings `rw` (9a-3's: iffEq and rewrite, eqTrans on, rewriteTrim off, R1 and R2
on) and `rwtrim` (the same with rewriteTrim), in capped processes (Test/capped.sh, chunks of 20 specs, one process at a
time), into eval/m9a4/sizes_N5/. `check` compares every `rw` record with 9a-3's (eval/m9a3/sizes_N5/results.jsonl)
field by field, times and memory left out; any difference is printed and exits 1.

The decision rule (6.3): the rerun is made only if the pooled clauses at N = 5 over the 300 rewriting specs (groups 1
and 2 without the controls), with rewriteTrim on, are at most 0.9 of 9a-3's.

The rerun: 9a-3's specs, settings and limits (`SOLVE_BY_SAT_EVAL_FLAGS=nodeBounds,exclusivePairs,iffEq,rewrite,
rewriteTrim`, the driver's defaults), with the 6.3 stop rule in the driver (SOLVE_BY_SAT_EVAL_M9A4=eval/m9a4/expect.jsonl,
exit 11). Resumable: run the same command again.
"""
import json, os, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "Test"))
from m9a2_run import capped_loop, load  # noqa: E402

EXE = os.path.join(ROOT, ".lake/build/bin/eval_run")
OUT = os.path.join(ROOT, "eval", "m9a4")
A3 = os.path.join(ROOT, "eval", "m9a3")
CHUNK = 20
REWRITING = ("g1_rewrite_B", "g1_rewrite_A", "rewrite_B", "rewrite_A")
FLAGS = "nodeBounds,exclusivePairs,iffEq,rewrite,rewriteTrim"
VOLATILE = {"encode_ms", "forest_ms", "hwm_mb"}
FRESH = ("rewrite_B", "rewrite_A", "control")


def spec_lines():
    return [l for l in open(os.path.join(A3, "specs.jsonl")) if l.strip()]


def sizes():
    out = os.path.join(OUT, "sizes_N5")
    os.makedirs(os.path.join(out, "chunks"), exist_ok=True)
    results, started = os.path.join(out, "results.jsonl"), os.path.join(out, "started.jsonl")
    for p in (results, started):
        open(p, "a").close()
    lines = spec_lines()
    t0 = time.time()
    rc = 0
    for i in range(0, len(lines), CHUNK):
        part = lines[i:i + CHUNK]
        want = [f"{json.loads(l)['key']}|{st}" for l in part for st in ("rw", "rwtrim")]
        if all(w in {r["key"] for r in load(results)} for w in want):
            continue
        cs = os.path.join(out, "chunks", f"{i // CHUNK:03d}.jsonl")
        open(cs, "w").write("".join(part))
        rc, _ = capped_loop([EXE, "sizes9a", cs, results, started, "5", "rw,rwtrim"], results, started, want,
                            f"sizes chunk {i // CHUNK}")
        if rc:
            break
    tp = os.path.join(out, "timing.json")
    old = json.load(open(tp)) if os.path.exists(tp) else {"wall_s": 0.0}
    json.dump({"wall_s": round(old["wall_s"] + time.time() - t0, 1)}, open(tp, "w"))
    return rc


def check():
    groups = {json.loads(l)["key"]: json.loads(l)["group"] for l in spec_lines()}
    old = {r["point"]: r for r in load(os.path.join(A3, "sizes_N5", "results.jsonl"))}
    new = {}
    for r in load(os.path.join(OUT, "sizes_N5", "results.jsonl")):
        new[(r["point"], r["setting"])] = r
    bad = 0
    for k in groups:
        a, b = old.get(k), new.get((k, "rw"))
        if a is None or b is None:
            print(f"MISSING {k}: 9a-3 {a is not None}, 9a-4 off {b is not None}"); bad += 1; continue
        ka = {f: v for f, v in a.items() if f not in VOLATILE}
        kb = {f: v for f, v in b.items() if f not in VOLATILE}
        if ka != kb:
            bad += 1
            diff = sorted(f for f in set(ka) | set(kb) if ka.get(f) != kb.get(f))
            print(f"DIFFERS {k}: {diff}")
    print(f"off-switch of the measurement: {len(groups) - bad} of {len(groups)} specs equal 9a-3's sizes_N5 "
          f"(every field but times and memory)")
    pooled = {"9a3": 0, "trim": 0}
    ok = True
    for k, g in groups.items():
        if g not in REWRITING:
            continue
        a, t = old[k], new.get((k, "rwtrim"))
        if a.get("status") != "ok" or t is None or t.get("status") != "ok":
            print(f"not ok: {k}: 9a-3 {a.get('status')}, trim {None if t is None else t.get('status')}"); ok = False
            continue
        pooled["9a3"] += a["clauses"]
        pooled["trim"] += t["clauses"]
    ratio = pooled["trim"] / pooled["9a3"]
    rerun = ok and ratio <= 0.9
    dec = {"pooled_clauses_9a3": pooled["9a3"], "pooled_clauses_trim": pooled["trim"], "ratio": round(ratio, 6),
           "threshold": 0.9, "all_ok": ok, "rerun": rerun, "specs": sum(g in REWRITING for g in groups.values())}
    json.dump(dec, open(os.path.join(OUT, "decision.json"), "w"), indent=1, sort_keys=True)
    open(os.path.join(OUT, "decision.json"), "a").write("\n")
    print(f"decision rule (6.3): pooled clauses at N = 5 over the {dec['specs']} rewriting specs: 9a-3 {pooled['9a3']:,}, "
          f"rewriteTrim {pooled['trim']:,}, ratio {ratio:.4f} (threshold 0.9): "
          f"{'rerun' if rerun else 'no rerun'}")
    return 1 if bad else 0


def run_specs(which):
    sp = [json.loads(l) for l in spec_lines()]
    if which == "full":
        return sp
    g1 = [s for s in sp if s["group"].startswith("g1_")][:10]
    return g1 + [s for g in FRESH for s in [x for x in sp if x["group"] == g][:5]]


def runs(which):
    dec = json.load(open(os.path.join(OUT, "decision.json")))
    if not dec["rerun"]:
        print("the decision rule says no rerun"); return 0
    sp = run_specs(which)
    path = os.path.join(OUT, f"specs_run_{which}.jsonl")
    with open(path, "w") as f:
        for s in sp:
            f.write(json.dumps(s, sort_keys=True) + "\n")
    env = dict(os.environ, SOLVE_BY_SAT_EVAL_FLAGS=FLAGS, SOLVE_BY_SAT_EVAL_M9A4=os.path.join(OUT, "expect.jsonl"))
    env.pop("SOLVE_BY_SAT_EVAL_COMPARE", None)
    env.pop("SOLVE_BY_SAT_EVAL_M9A3", None)
    p = subprocess.run(["python3", os.path.join(ROOT, "Test/eval_driver.py"), "run", path, os.path.join(OUT, "runs")],
                       cwd=ROOT, env=env)
    return p.returncode


def project():
    res = {r["key"]: r for r in load(os.path.join(OUT, "runs", "results.jsonl"))}
    by = {}
    for s in run_specs("pilot"):
        g = "group 1" if s["group"].startswith("g1_") else s["group"]
        r = res[s["key"]]
        by.setdefault(g, []).append(r["total_ms"] / 1000 if "total_ms" in r else 300.0)
    n_full = {"group 1": 200, "rewrite_B": 100, "rewrite_A": 50, "control": 50}
    lines = ["# 9a-4 pilot: projection of the rerun (M9_PLAN 6.3, as 9a-3's 4.5)", "",
             "| group | pilot runs | mean s per run (a crash counted as the 300 s watchdog) | runs in the full run | projected h |",
             "| --- | --- | --- | --- | --- |"]
    tot = 0.0
    for g in ("group 1", "rewrite_B", "rewrite_A", "control"):
        m = sum(by[g]) / len(by[g])
        tot += m * n_full[g] / 3600
        lines.append(f"| {g} | {len(by[g])} | {m:.1f} | {n_full[g]} | {m * n_full[g] / 3600:.2f} |")
    lines += ["", f"- **Total: {tot:.1f} h** of runs (the bound is about 24 h; the driver adds a few seconds per shard)."]
    os.makedirs(os.path.join(OUT, "pilot"), exist_ok=True)
    open(os.path.join(OUT, "pilot", "PROJECTION.md"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 0


def main(a):
    if a[:1] == ["project"]:
        return project()
    if a[:1] == ["sizes"]:
        return sizes()
    if a[:1] == ["check"]:
        return check()
    if a[:1] == ["runs"] and len(a) == 2:
        return runs(a[1])
    print(__doc__); return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
