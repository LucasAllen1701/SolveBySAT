#!/usr/bin/env python3
"""9c-2 (M9_PLAN 6.10, "The evaluation"; step 7): the evaluation's specs and stop-rule expectations.

  python3 Test/m9c2_setup.py specs    eval/m9c2/specs_{B3,F2,B2,R}.jsonl, expect_{B3,F2,B2,R}.jsonl, shapetest_F2.tsv

Group B3: the third benchmark's 24 goals (eval/m9c2/bench3.jsonl, run kind "bench3"), each with its listed principles
(`using`, the manifest's U). Group F2: 9c's 139 specs unchanged, each with `using` = its family 2 obstacles
(eval/m9c/inputs/population_F2.jsonl: the obstacles whose family is "2") that pass 6.10's shape test (`eval_run
shapetest`, whose verdicts are written to shapetest_F2.tsv), in the population's order. Groups B2 and R: 9c's specs
unchanged. The expectations: B3 `plain`; F2 9c's own (mode `f2`, milestone 7's UNSAT Ns); B2 and R `regr` against the
same spec's record in 9c's run (eval/m9c/runs/B2_rwci, eval/m9c/runs/R).

Any check that fails stops with exit 5.
"""
import hashlib, json, os, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "eval", "m9c2")
M9C = os.path.join(ROOT, "eval", "m9c")
EXE = os.path.join(ROOT, ".lake/build/bin/eval_run")
BENCH3_MD5 = "64746fbd564b94ae02a712d9f07942ba"


def load(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def dump(p, rows):
    with open(p, "w") as f:
        for r in rows:
            f.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")


def md5(p):
    return hashlib.md5(open(p, "rb").read()).hexdigest()


def stop(msg):
    print("STOP: " + msg)
    sys.exit(5)


def specs():
    if md5(os.path.join(OUT, "bench3.jsonl")) != BENCH3_MD5:
        stop("eval/m9c2/bench3.jsonl is not the committed manifest")
    for line in open(os.path.join(M9C, "inputs", "MD5SUMS")):
        m, f = line.split()
        if md5(os.path.join(M9C, "inputs", f)) != m:
            stop(f"eval/m9c/inputs/{f} has md5 {md5(os.path.join(M9C, 'inputs', f))}, not {m}")
    # group B3
    B3 = [{"key": b["key"], "id": b["key"].split(":", 1)[1], "run": "bench3", "tier": "A", "thm": b["thm"],
           "H": b["H"], "using": b["U"], "baselines": False, "group": "B3", "area": b["area"], "label": b["label"]}
          for b in load(os.path.join(OUT, "bench3.jsonl"))]
    if len(B3) != 24:
        stop(f"bench3.jsonl has {len(B3)} goals, not 24")
    # group F2: 9c's specs with `using`
    F2_9c = load(os.path.join(M9C, "specs_F2.jsonl"))
    pop = {p["key"]: p for p in load(os.path.join(M9C, "inputs", "population_F2.jsonl"))}
    fam2 = {k: [o for o, f in zip(p["obstacles"], p["families"]) if f == "2"] for k, p in pop.items()}
    names = sorted({o for s in F2_9c for o in fam2[s["key"]]})
    p = subprocess.run([EXE, "shapetest"] + names, cwd=ROOT, capture_output=True, text=True)
    if p.returncode != 0:
        stop(f"eval_run shapetest exited {p.returncode}: {p.stderr[:500]}")
    verdict = {}
    for line in p.stdout.splitlines():
        n, v, w = line.split("\t", 2)
        verdict[n] = (v, w)
    if set(verdict) != set(names):
        stop("eval_run shapetest did not answer every name")
    with open(os.path.join(OUT, "shapetest_F2.tsv"), "w") as f:
        for n in names:
            f.write(f"{n}\t{verdict[n][0]}\t{verdict[n][1]}\n")
    F2 = [dict(s, **{"using": [o for o in fam2[s["key"]] if verdict[o][0] == "accepted"]}) for s in F2_9c]
    # groups B2 and R: 9c's specs, 9c's records as the reference
    B2 = load(os.path.join(M9C, "specs_B2.jsonl"))
    R = load(os.path.join(M9C, "specs_R.jsonl"))
    rB2 = {r["key"]: r for r in load(os.path.join(M9C, "runs", "B2_rwci", "results.jsonl"))}
    rR = {r["key"]: r for r in load(os.path.join(M9C, "runs", "R", "results.jsonl"))}
    if len(B2) != 40 or set(rB2) != {s["key"] for s in B2}:
        stop("9c's group B2 and its B2_rwci run do not match (40 each)")
    if len(R) != 400 or set(rR) != {s["key"] for s in R}:
        stop("9c's group R and its R run do not match (400 each)")
    if len(F2) != 139:
        stop(f"9c's group F2 has {len(F2)} specs, not 139")
    for name, rows in (("B3", B3), ("F2", F2), ("B2", B2), ("R", R)):
        dump(os.path.join(OUT, f"specs_{name}.jsonl"), rows)
    dump(os.path.join(OUT, "expect_B3.jsonl"), [{"key": s["key"], "mode": "plain"} for s in B3])
    dump(os.path.join(OUT, "expect_F2.jsonl"), load(os.path.join(M9C, "expect_F2.jsonl")))
    dump(os.path.join(OUT, "expect_B2.jsonl"), [{"key": s["key"], "mode": "regr", "ref": rB2[s["key"]]} for s in B2])
    dump(os.path.join(OUT, "expect_R.jsonl"), [{"key": s["key"], "mode": "regr", "ref": rR[s["key"]]} for s in R])
    for f in ("shapetest_F2.tsv", "specs_B3.jsonl", "specs_F2.jsonl", "specs_B2.jsonl", "specs_R.jsonl",
              "expect_B3.jsonl", "expect_F2.jsonl", "expect_B2.jsonl", "expect_R.jsonl"):
        print(f"  {md5(os.path.join(OUT, f))}  {f}")
    acc = [n for n in names if verdict[n][0] == "accepted"]
    print(f"group B3 {len(B3)}, group F2 {len(F2)} ({sum(1 for s in F2 if s['using'])} with a listed principle; "
          f"{len(acc)} of {len(names)} family 2 obstacles accepted), group B2 {len(B2)}, group R {len(R)}")


if __name__ == "__main__":
    if sys.argv[1:] == ["specs"]:
        specs()
    else:
        print(__doc__)
        sys.exit(2)
