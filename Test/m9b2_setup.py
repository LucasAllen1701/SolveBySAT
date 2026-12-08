#!/usr/bin/env python3
"""9b-2 (M9_PLAN 6.12, "The evaluation"): the evaluation's inputs, sample, specs and stop-rule expectations.

  python3 Test/m9b2_setup.py inputs M7DATA   group F3's population with E5's own code (M7DATA/eval/report.py, a
                                             worktree of tag m7-data), into eval/m9b2/inputs/
  python3 Test/m9b2_setup.py specs           eval/m9b2/sample_F3.tsv, specs_{B4,F3,B,R}.jsonl, expect_{B4,F3,B,R}.jsonl,
                                             from eval/m9b2/inputs/, eval/m9b2/bench4.jsonl, 9b's specs and 9a-5's runs

Group F3 (6.12): main-run goals accepted by the compiler and not proved in milestone 7 (E5's population,
`report.m8_population`), whose E5 obstacles (`report.m8_obstacles`, `report.m8_family`) all lie in families 3A, 1 and
2, with at least one classical constant: `Classical.byContradiction`, `Classical.byCases`, `Classical.em`,
`Decidable.byContradiction`, `Decidable.byCases`, `Decidable.em`, `Classical.not_not`, `Decidable.not_not`. The same
code gives E5's 3A-only population (522 Tier A, 946 Tier B, EVAL.md E5) and 9c's group F2 (157, 39); `inputs` checks
both. In E5's fixed table (m7-data eval/m8_families.json) the four `byContradiction`/`byCases` constants are in family 1
and the other four are out of reach, so a goal with one of those four has an obstacle outside 3A, 1, 2 and is not in
F3; `inputs` records, for information only, how many goals they would have added. The sample: up to 100 per tier,
ranked by the SHA-256 of "90601:<key>" (ascending, ties by key), all of them if fewer.

F3 is empty (0 per tier): every population goal with a classical constant (128 Tier A, 79 Tier B) also has an
out-of-reach obstacle, mostly `of_decide_eq_true`. The owner's decision (6 December 2026): F3 is recorded as
pre-registered with its population of 0, and no substitute group is added. `inputs` writes those goals, with their
classical constants and out-of-reach obstacles, to inputs/classical_population.jsonl, for the reason in NOTES.md and
EVAL9B2.md. `specs` writes no F3 specs.

Group B4: the classical benchmark's 24 goals (eval/m9b2/bench4.jsonl, run kind "bench4"). Group B: 9b's benchmark
(eval/m9b/specs_B.jsonl). Group R: 9b's group R (eval/m9b/specs_R.jsonl). The expectations of B and R are 9a-5's
same-machine strict records (eval/m9a5/runs/strict_B, strict_R); F3's are milestone 7's UNSAT Ns.

Any check that fails stops with exit 5.
"""
import hashlib, json, os, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "eval", "m9b2")
INP = os.path.join(OUT, "inputs")
sys.path.insert(0, os.path.join(ROOT, "Test"))
SEED = 90601
TAKE = 100
EXPECT_3A = {"A": 522, "B": 946}
EXPECT_F2 = {"A": 157, "B": 39}   # eval/m9c/inputs/population_F2.json
M7_FINAL_MD5 = "944cc58e53ee2b4ce17ee1e83d29bab1"
BENCH4_MD5 = "6ffe73653ae8965127de42e0ae8de592"   # eval/m9b2/bench4.jsonl as committed in 3fda620 (NOTES, 9b-2, step 2)
CLASSICAL = ["Classical.byContradiction", "Classical.byCases", "Classical.em", "Decidable.byContradiction",
             "Decidable.byCases", "Decidable.em", "Classical.not_not", "Decidable.not_not"]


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
    pop, sizes, allcl = [], {}, []
    fams = {c: R.m8_family(d, c) for c in CLASSICAL}
    for t in "AB":
        ks = R.m8_population(d, t)
        obs = {k: R.m8_obstacles(d, k) for k in ks}
        fam = {k: {R.m8_family(d, x) for x in obs[k]} for k in ks}
        n3a = sum(1 for k in ks if fam[k] == {"3A"})
        if n3a != EXPECT_3A[t]:
            stop(f"E5's 3A-only population of Tier {t} is {n3a}, EVAL.md E5 says {EXPECT_3A[t]}")
        nf2 = sum(1 for k in ks if fam[k] and fam[k] <= {"3A", "1", "2"} and "2" in fam[k])
        if nf2 != EXPECT_F2[t]:
            stop(f"9c's group F2 of Tier {t} would be {nf2} by this code, 9c recorded {EXPECT_F2[t]}")
        inside = [k for k in ks if fam[k] and fam[k] <= {"3A", "1", "2"}]
        fk = [k for k in inside if any(x in CLASSICAL for x in obs[k])]
        # for information only: goals with a classical constant whose other obstacles are in 3A, 1, 2, that the
        # out-of-reach classical constants keep out of F3
        out_cl = [k for k in ks if any(x in CLASSICAL for x in obs[k]) and k not in fk and
                  all(R.m8_family(d, x) in ("3A", "1", "2") for x in obs[k] if not (x in CLASSICAL and fams[x] == "out"))]
        by_const = {c: sum(1 for k in fk if c in obs[k]) for c in CLASSICAL}
        # the owner's decision (6 December 2026): F3 is recorded as it is; the goals with a classical constant are
        # listed with their out-of-reach obstacles, for the reason in NOTES.md and EVAL9B2.md
        for k in ks:
            if any(x in CLASSICAL for x in obs[k]):
                allcl.append({"key": k, "tier": t, "classical": [x for x in obs[k] if x in CLASSICAL],
                              "out": [x for x in obs[k] if R.m8_family(d, x) == "out" and x not in CLASSICAL],
                              "families": sorted({R.m8_family(d, x) for x in obs[k]})})
        sizes[t] = {"population": len(ks), "group_F3": len(fk), "by_constant": by_const,
                    "with_family_2": sum(1 for k in fk if "2" in fam[k]),
                    "kept_out_by_out_of_reach_classical": len(out_cl),
                    "with_classical_constant": sum(1 for k in ks if any(x in CLASSICAL for x in obs[k]))}
        for k in fk:
            pop.append({"key": k, "tier": t, "id": d.specs[k]["id"], "obstacles": obs[k],
                        "families": [R.m8_family(d, x) for x in obs[k]]})
    keys = sorted(p["key"] for p in pop)
    os.makedirs(INP, exist_ok=True)
    dump(os.path.join(INP, "population_F3.jsonl"), sorted(pop, key=lambda p: p["key"]))
    dump(os.path.join(INP, "specs_m7_F3.jsonl"), [d.specs[k] for k in keys])
    dump(os.path.join(INP, "classical_population.jsonl"), sorted(allcl, key=lambda r: r["key"]))
    dump(os.path.join(INP, "final_m7_F3.jsonl"), [d.res[k] for k in keys])
    meta = {"code": "m7-data eval/report.py: m8_population, m8_obstacles, m8_family",
            "report_py_md5": md5(os.path.join(m7, "eval", "report.py")),
            "families_json_md5": md5(os.path.join(m7, "eval", "m8_families.json")),
            "final_results_md5": md5(final), "classical_families": fams, "sizes": sizes}
    json.dump(meta, open(os.path.join(INP, "population_F3.json"), "w"), indent=1, sort_keys=True)
    files = sorted(f for f in os.listdir(INP) if f != "MD5SUMS")
    with open(os.path.join(INP, "MD5SUMS"), "w") as f:
        for x in files:
            f.write(f"{md5(os.path.join(INP, x))}  {x}\n")
    print("E5's families of the classical constants: " + ", ".join(f"{c} {fams[c]}" for c in CLASSICAL))
    for t in "AB":
        s = sizes[t]
        print(f"group F3 Tier {t}: {s['group_F3']} of a population of {s['population']} (with family 2 "
              f"{s['with_family_2']}; by constant {', '.join(f'{c} {n}' for c, n in s['by_constant'].items() if n)}); "
              f"kept out by an out-of-reach classical constant: {s['kept_out_by_out_of_reach_classical']}")
    print(f"report.py {meta['report_py_md5']}")


def specs():
    for line in open(os.path.join(INP, "MD5SUMS")):
        m, f = line.split()
        if md5(os.path.join(INP, f)) != m:
            stop(f"inputs/{f} has md5 {md5(os.path.join(INP, f))}, not {m}")
    if md5(os.path.join(OUT, "bench4.jsonl")) != BENCH4_MD5:
        stop("eval/m9b2/bench4.jsonl is not the committed manifest")
    # group B4: the classical benchmark
    B4 = [{"key": b["key"], "id": b["key"].split(":", 1)[1], "run": "bench4", "tier": "A", "thm": b["thm"],
           "H": b["H"], "baselines": False, "group": "B4", "area": b["area"], "label": b["label"]}
          for b in load(os.path.join(OUT, "bench4.jsonl"))]
    if len(B4) != 24:
        stop(f"the benchmark has {len(B4)} goals, not 24")
    # group F3: the sample, empty (the owner's decision of 6 December 2026: no substitute)
    pop = load(os.path.join(INP, "population_F3.jsonl"))
    sample = []
    for t in "AB":
        sample += [(f"F3_{t}", k) for k in rank([p["key"] for p in pop if p["tier"] == t])[:TAKE]]
    if sample:
        stop("group F3 is not empty: this script does not write F3 specs")
    with open(os.path.join(OUT, "sample_F3.tsv"), "w") as f:
        for g, k in sample:
            f.write(f"{g}\t{k}\n")
    # groups B and R: 9b's specs, with 9a-5's strict records as the reference
    B = load(os.path.join(ROOT, "eval", "m9b", "specs_B.jsonl"))
    R = load(os.path.join(ROOT, "eval", "m9b", "specs_R.jsonl"))
    sB = {r["key"]: r for r in load(os.path.join(ROOT, "eval", "m9a5", "runs", "strict_B", "results.jsonl"))}
    sR = {r["key"]: r for r in load(os.path.join(ROOT, "eval", "m9a5", "runs", "strict_R", "results.jsonl"))}
    if len(B) != 40 or set(sB) != {s["key"] for s in B}:
        stop("9b's group B and 9a-5's strict_B do not match (40 each)")
    if len(R) != 400 or set(sR) != {s["key"] for s in R}:
        stop("9b's group R and 9a-5's strict_R do not match (400 each)")
    for name, rows in (("B4", B4), ("B", B), ("R", R)):
        dump(os.path.join(OUT, f"specs_{name}.jsonl"), rows)
    dump(os.path.join(OUT, "expect_B4.jsonl"), [{"key": s["key"], "mode": "plain"} for s in B4])
    dump(os.path.join(OUT, "expect_B.jsonl"), [{"key": s["key"], "mode": "regr", "ref": sB[s["key"]]} for s in B])
    dump(os.path.join(OUT, "expect_R.jsonl"), [{"key": s["key"], "mode": "regr", "ref": sR[s["key"]]} for s in R])
    for f in ("sample_F3.tsv", "specs_B4.jsonl", "specs_B.jsonl", "specs_R.jsonl", "expect_B4.jsonl", "expect_B.jsonl",
              "expect_R.jsonl"):
        print(f"  {md5(os.path.join(OUT, f))}  {f}")
    print(f"group B4 {len(B4)}, group F3 {len(sample)} (empty), group B {len(B)}, group R {len(R)}")


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["inputs"] and len(a) == 2:
        inputs(a[1])
    elif a == ["specs"]:
        specs()
    else:
        print(__doc__); sys.exit(2)
