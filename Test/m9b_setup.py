#!/usr/bin/env python3
"""9b (M9_PLAN 5.4): the evaluation's inputs, sample, specs and stop-rule expectations.

  python3 Test/m9b_setup.py inputs M7DATA   group F's population with E5's own code (M7DATA/eval/report.py, a
                                            worktree of tag m7-data), into eval/m9b/inputs/
  python3 Test/m9b_setup.py specs           eval/m9b/sample_F.tsv, specs_{B,F,R}.jsonl, expect.jsonl, from
                                            eval/m9b/inputs/, eval/m9b/bench.jsonl and 9a-4's files only

Group F (5.4): main-run goals accepted by the compiler and not proved in milestone 7 (E5's population,
`report.m8_population`), whose E5 obstacles (`report.m8_obstacles`, `report.m8_family`) all lie in families 3A and 1,
with at least one in family 1. The same code gives E5's 3A-only population, 522 Tier A and 946 Tier B (EVAL.md E5);
`inputs` checks that, as 8a's setup did. The sample: up to 100 per tier, ranked by the SHA-256 of "90401:<key>"
(ascending, ties by key), all of them if fewer.

Group B (5.3, 5.4): the benchmark's 40 goals, in four settings. Group R: 9a-4's 400 specs
(eval/m9a4/specs_run_full.jsonl), with `cases` added to 9a-4's settings; the expectations are 9a-4's outcomes
(eval/m9a4/runs/results.jsonl).

Any check that fails stops with exit 5.
"""
import hashlib, json, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "eval", "m9b")
INP = os.path.join(OUT, "inputs")
sys.path.insert(0, os.path.join(ROOT, "Test"))
SEED = 90401
TAKE = 100
EXPECT_3A = {"A": 522, "B": 946}
M7_FINAL_MD5 = "944cc58e53ee2b4ce17ee1e83d29bab1"
BENCH_MD5 = "e81d31ba67737403108d7bf02f5bdae4"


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


def rank(keys):
    return sorted(keys, key=lambda k: (hashlib.sha256(f"{SEED}:{k}".encode()).hexdigest(), k))


def inputs(m7):
    final = os.path.join(m7, "eval", "final", "results.jsonl")
    if md5(final) != M7_FINAL_MD5:
        stop(f"{final} has md5 {md5(final)}, not {M7_FINAL_MD5}")
    sys.path.insert(0, os.path.join(m7, "eval"))
    import report as R   # m7-data's own report.py, reading m7-data's eval/
    d = R.Data()
    pop, sizes = [], {}
    for t in "AB":
        ks = R.m8_population(d, t)
        fam = {k: {R.m8_family(d, x) for x in R.m8_obstacles(d, k)} for k in ks}
        n3a = sum(1 for k in ks if fam[k] == {"3A"})
        if n3a != EXPECT_3A[t]:
            stop(f"E5's 3A-only population of Tier {t} is {n3a}, EVAL.md E5 says {EXPECT_3A[t]}")
        fk = [k for k in ks if fam[k] and fam[k] <= {"3A", "1"} and "1" in fam[k]]
        sizes[t] = {"population": len(ks), "group_F": len(fk), "family_1_only": sum(1 for k in fk if fam[k] == {"1"})}
        for k in fk:
            obs = R.m8_obstacles(d, k)
            pop.append({"key": k, "tier": t, "id": d.specs[k]["id"], "obstacles": obs,
                        "families": [R.m8_family(d, x) for x in obs]})
    keys = sorted(p["key"] for p in pop)
    os.makedirs(INP, exist_ok=True)
    dump(os.path.join(INP, "population_F.jsonl"), sorted(pop, key=lambda p: p["key"]))
    dump(os.path.join(INP, "specs_m7_F.jsonl"), [d.specs[k] for k in keys])
    dump(os.path.join(INP, "final_m7_F.jsonl"), [d.res[k] for k in keys])
    meta = {"code": "m7-data eval/report.py: m8_population, m8_obstacles, m8_family",
            "report_py_md5": md5(os.path.join(m7, "eval", "report.py")),
            "final_results_md5": md5(final), "sizes": sizes}
    json.dump(meta, open(os.path.join(INP, "population_F.json"), "w"), indent=1, sort_keys=True)
    files = sorted(f for f in os.listdir(INP) if f != "MD5SUMS")
    with open(os.path.join(INP, "MD5SUMS"), "w") as f:
        for x in files:
            f.write(f"{md5(os.path.join(INP, x))}  {x}\n")
    print(f"group F: Tier A {sizes['A']['group_F']}, Tier B {sizes['B']['group_F']} "
          f"(family 1 only: {sizes['A']['family_1_only'] + sizes['B']['family_1_only']}); report.py {meta['report_py_md5']}")


def specs():
    from eval_driver import reference_of
    for line in open(os.path.join(INP, "MD5SUMS")):
        m, f = line.split()
        if md5(os.path.join(INP, f)) != m:
            stop(f"inputs/{f} has md5 {md5(os.path.join(INP, f))}, not {m}")
    if md5(os.path.join(OUT, "bench.jsonl")) != BENCH_MD5:
        stop("eval/m9b/bench.jsonl is not the committed manifest")
    # group B: the benchmark
    B = [{"key": b["key"], "id": b["key"].split(":", 1)[1], "run": "bench", "tier": "A", "thm": b["thm"],
          "H": b["H"], "baselines": False, "group": "B", "area": b["area"], "label": b["label"]}
         for b in load(os.path.join(OUT, "bench.jsonl"))]
    # group F: the sample, all of the population (fewer than 100 per tier)
    pop = load(os.path.join(INP, "population_F.jsonl"))
    m7spec = {s["key"]: s for s in load(os.path.join(INP, "specs_m7_F.jsonl"))}
    m7res = {r["key"]: r for r in load(os.path.join(INP, "final_m7_F.jsonl"))}
    sample = []
    for t in "AB":
        ks = rank([p["key"] for p in pop if p["tier"] == t])[:TAKE]
        sample += [(f"F_{t}", k) for k in ks]
    with open(os.path.join(OUT, "sample_F.tsv"), "w") as f:
        for g, k in sample:
            f.write(f"{g}\t{k}\n")
    F = [dict(m7spec[k], baselines=False, group=g) for g, k in sample]
    # group R: 9a-4's specs
    R4 = load(os.path.join(ROOT, "eval", "m9a4", "specs_run_full.jsonl"))
    res4 = {r["key"]: r for r in load(os.path.join(ROOT, "eval", "m9a4", "runs", "results.jsonl"))}
    if len(R4) != 400 or set(res4) != {s["key"] for s in R4}:
        stop("9a-4's specs and results do not match (400 each)")
    R = [dict(s, group="R/" + s["group"]) for s in R4]
    dump(os.path.join(OUT, "specs_B.jsonl"), B)
    dump(os.path.join(OUT, "specs_F.jsonl"), F)
    dump(os.path.join(OUT, "specs_R.jsonl"), R)
    exp = [{"key": s["key"], "group": "B"} for s in B]
    for s in F:
        unsat, n7 = reference_of(m7res[s["key"]])
        exp.append({"key": s["key"], "group": s["group"], "m7_outcome": m7res[s["key"]]["outcome"],
                    "m7_unsat": sorted(unsat)})
    for s in R:
        r = res4[s["key"]]
        exp.append({"key": s["key"], "group": s["group"], "a4_outcome": r["outcome"],
                    "a4_N": r.get("N") if r["outcome"] == "proved" else None})
    dump(os.path.join(OUT, "expect.jsonl"), exp)
    for f in ("sample_F.tsv", "specs_B.jsonl", "specs_F.jsonl", "specs_R.jsonl", "expect.jsonl"):
        print(f"  {md5(os.path.join(OUT, f))}  {f}")
    print(f"group B {len(B)}, group F {len(F)} (A {sum(g == 'F_A' for g, _ in sample)}, "
          f"B {sum(g == 'F_B' for g, _ in sample)}), group R {len(R)}")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["inputs"] and len(a) == 2:
        inputs(a[1])
    elif a == ["specs"]:
        specs()
    else:
        print(__doc__); sys.exit(2)
