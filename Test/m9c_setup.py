#!/usr/bin/env python3
"""9c (M9_PLAN 6.8, "The evaluation"): the evaluation's inputs, sample, specs and stop-rule expectations.

  python3 Test/m9c_setup.py inputs M7DATA   group F2's population with E5's own code (M7DATA/eval/report.py, a
                                            worktree of tag m7-data), into eval/m9c/inputs/
  python3 Test/m9c_setup.py specs           eval/m9c/sample_F2.tsv, specs_{B2,F2,B,R}.jsonl, expect_{B2,F2,B,R}.jsonl,
                                            from eval/m9c/inputs/, eval/m9c/bench2.jsonl, 9b's specs and 9a-5's runs

Group F2 (6.8): main-run goals accepted by the compiler and not proved in milestone 7 (E5's population,
`report.m8_population`), whose E5 obstacles (`report.m8_obstacles`, `report.m8_family`) all lie in families 3A, 1 and
2, with at least one in family 2. The same code gives E5's 3A-only population, 522 Tier A and 946 Tier B (EVAL.md E5),
and 9b's group F (families 3A and 1, at least one 1: Tier A 43, Tier B 6); `inputs` checks both. The sample: up to 100
per tier, ranked by the SHA-256 of "90501:<key>" (ascending, ties by key), all of them if fewer.

Group B2: the inductive benchmark's 40 goals (eval/m9c/bench2.jsonl, run kind "bench2"). Group B: 9b's benchmark
(eval/m9b/specs_B.jsonl). Group R: 9b's group R (eval/m9b/specs_R.jsonl). The expectations of B and R are 9a-5's
same-machine strict records (eval/m9a5/runs/strict_B, strict_R); F2's are milestone 7's UNSAT Ns.

Any check that fails stops with exit 5.
"""
import hashlib, json, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "eval", "m9c")
INP = os.path.join(OUT, "inputs")
sys.path.insert(0, os.path.join(ROOT, "Test"))
SEED = 90501
TAKE = 100
EXPECT_3A = {"A": 522, "B": 946}
EXPECT_F = {"A": 43, "B": 6}   # eval/m9b/inputs/population_F.json
M7_FINAL_MD5 = "944cc58e53ee2b4ce17ee1e83d29bab1"
BENCH2_MD5 = "a391c2fafafddb750ad277d1a79db769"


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
        nf = sum(1 for k in ks if fam[k] and fam[k] <= {"3A", "1"} and "1" in fam[k])
        if nf != EXPECT_F[t]:
            stop(f"9b's group F of Tier {t} would be {nf} by this code, 9b recorded {EXPECT_F[t]}")
        if len(ks) != json.load(open(os.path.join(ROOT, "eval", "m9b", "inputs", "population_F.json")))["sizes"][t]["population"]:
            stop(f"E5's population of Tier {t} is {len(ks)}, not 9b's")
        fk = [k for k in ks if fam[k] and fam[k] <= {"3A", "1", "2"} and "2" in fam[k]]
        sizes[t] = {"population": len(ks), "group_F2": len(fk),
                    "family_2_only": sum(1 for k in fk if fam[k] == {"2"}),
                    "with_family_1": sum(1 for k in fk if "1" in fam[k])}
        for k in fk:
            obs = R.m8_obstacles(d, k)
            pop.append({"key": k, "tier": t, "id": d.specs[k]["id"], "obstacles": obs,
                        "families": [R.m8_family(d, x) for x in obs]})
    keys = sorted(p["key"] for p in pop)
    os.makedirs(INP, exist_ok=True)
    dump(os.path.join(INP, "population_F2.jsonl"), sorted(pop, key=lambda p: p["key"]))
    dump(os.path.join(INP, "specs_m7_F2.jsonl"), [d.specs[k] for k in keys])
    dump(os.path.join(INP, "final_m7_F2.jsonl"), [d.res[k] for k in keys])
    meta = {"code": "m7-data eval/report.py: m8_population, m8_obstacles, m8_family",
            "report_py_md5": md5(os.path.join(m7, "eval", "report.py")),
            "final_results_md5": md5(final), "sizes": sizes}
    json.dump(meta, open(os.path.join(INP, "population_F2.json"), "w"), indent=1, sort_keys=True)
    files = sorted(f for f in os.listdir(INP) if f != "MD5SUMS")
    with open(os.path.join(INP, "MD5SUMS"), "w") as f:
        for x in files:
            f.write(f"{md5(os.path.join(INP, x))}  {x}\n")
    for t in "AB":
        s = sizes[t]
        print(f"group F2 Tier {t}: {s['group_F2']} of a population of {s['population']} "
              f"(family 2 only {s['family_2_only']}, with family 1 {s['with_family_1']})")
    print(f"report.py {meta['report_py_md5']}")


def specs():
    from eval_driver import reference_of
    for line in open(os.path.join(INP, "MD5SUMS")):
        m, f = line.split()
        if md5(os.path.join(INP, f)) != m:
            stop(f"inputs/{f} has md5 {md5(os.path.join(INP, f))}, not {m}")
    if md5(os.path.join(OUT, "bench2.jsonl")) != BENCH2_MD5:
        stop("eval/m9c/bench2.jsonl is not the committed manifest")
    # group B2: the inductive benchmark
    B2 = [{"key": b["key"], "id": b["key"].split(":", 1)[1], "run": "bench2", "tier": "A", "thm": b["thm"],
           "H": b["H"], "baselines": False, "group": "B2", "area": b["area"], "label": b["label"]}
          for b in load(os.path.join(OUT, "bench2.jsonl"))]
    # group F2: the sample
    pop = load(os.path.join(INP, "population_F2.jsonl"))
    m7spec = {s["key"]: s for s in load(os.path.join(INP, "specs_m7_F2.jsonl"))}
    m7res = {r["key"]: r for r in load(os.path.join(INP, "final_m7_F2.jsonl"))}
    sample = []
    for t in "AB":
        ks = rank([p["key"] for p in pop if p["tier"] == t])[:TAKE]
        sample += [(f"F2_{t}", k) for k in ks]
    with open(os.path.join(OUT, "sample_F2.tsv"), "w") as f:
        for g, k in sample:
            f.write(f"{g}\t{k}\n")
    F2 = [dict(m7spec[k], baselines=False, group=g) for g, k in sample]
    # groups B and R: 9b's specs, with 9a-5's strict records as the reference
    B = load(os.path.join(ROOT, "eval", "m9b", "specs_B.jsonl"))
    R = load(os.path.join(ROOT, "eval", "m9b", "specs_R.jsonl"))
    sB = {r["key"]: r for r in load(os.path.join(ROOT, "eval", "m9a5", "runs", "strict_B", "results.jsonl"))}
    sR = {r["key"]: r for r in load(os.path.join(ROOT, "eval", "m9a5", "runs", "strict_R", "results.jsonl"))}
    if len(B) != 40 or set(sB) != {s["key"] for s in B}:
        stop("9b's group B and 9a-5's strict_B do not match (40 each)")
    if len(R) != 400 or set(sR) != {s["key"] for s in R}:
        stop("9b's group R and 9a-5's strict_R do not match (400 each)")
    for name, rows in (("B2", B2), ("F2", F2), ("B", B), ("R", R)):
        dump(os.path.join(OUT, f"specs_{name}.jsonl"), rows)
    dump(os.path.join(OUT, "expect_B2.jsonl"), [{"key": s["key"], "mode": "plain"} for s in B2])
    exp = []
    for s in F2:
        unsat, _ = reference_of(m7res[s["key"]])
        exp.append({"key": s["key"], "mode": "f2", "group": s["group"], "m7_outcome": m7res[s["key"]]["outcome"],
                    "m7_unsat": sorted(unsat)})
    dump(os.path.join(OUT, "expect_F2.jsonl"), exp)
    dump(os.path.join(OUT, "expect_B.jsonl"), [{"key": s["key"], "mode": "regr", "ref": sB[s["key"]]} for s in B])
    dump(os.path.join(OUT, "expect_R.jsonl"), [{"key": s["key"], "mode": "regr", "ref": sR[s["key"]]} for s in R])
    for f in ("sample_F2.tsv", "specs_B2.jsonl", "specs_F2.jsonl", "specs_B.jsonl", "specs_R.jsonl",
              "expect_B2.jsonl", "expect_F2.jsonl", "expect_B.jsonl", "expect_R.jsonl"):
        print(f"  {md5(os.path.join(OUT, f))}  {f}")
    print(f"group B2 {len(B2)}, group F2 {len(F2)} (A {sum(g == 'F2_A' for g, _ in sample)}, "
          f"B {sum(g == 'F2_B' for g, _ in sample)}), group B {len(B)}, group R {len(R)}")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["inputs"] and len(a) == 2:
        inputs(a[1])
    elif a == ["specs"]:
        specs()
    else:
        print(__doc__); sys.exit(2)
