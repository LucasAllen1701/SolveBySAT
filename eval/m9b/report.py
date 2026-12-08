#!/usr/bin/env python3
"""Milestone 9b (M9_PLAN 5.4): eval/m9b/EVAL9B.md from the data files alone.

  python3 eval/m9b/report.py

Reads eval/m9b/specs_{B,F,R}.jsonl, eval/m9b/bench.jsonl, eval/m9b/inputs/population_F.json, the runs
eval/m9b/runs/<run>/results.jsonl and driver.jsonl (B_off, B_cases, B_rw, B_all, F, R), the sizes
eval/m9b/sizes_N5/results.jsonl, and 9a-4's eval/m9a4/runs/results.jsonl. The data guard: if any file is missing,
any run lacks a result for one of its specs, or the sizes lack a record, it prints what is missing and exits 1,
writing nothing. The output depends only on the data (sorted everywhere, no times of day).
"""
import json, os, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
RUNS = [("B_off", "B", "every milestone 9 option off"), ("B_cases", "B", "cases"),
        ("B_rw", "B", "iffEq, rewrite"), ("B_all", "B", "cases, iffEq, rewrite"),
        ("F", "F", "cases, iffEq, rewrite"), ("R", "R", "9a-4's (iffEq, rewrite, rewriteTrim) with cases")]
OUTCOMES = ["proved", "no_proof_le_Nmax", "timeout", "crash", "limitation", "compile_error", "goal_rejected",
            "decoder_bug", "solver_error"]
ELIMS = ["Or.elim", "Exists.elim", "False.elim"]
KINDS = ["subst", "congr", "refl", "symm", "trans"]
SIZES = os.path.join(HERE, "sizes_N5", "results.jsonl")
A4 = os.path.join(ROOT, "eval", "m9a4", "runs", "results.jsonl")


def load(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def fmt(n):
    return f"{n:,}"


def end_N(r):
    """The N at which an unproved run ended: Nmax, the timed-out N, or the crash's N (as `cell` prints)."""
    o = r.get("outcome")
    if o == "no_proof_le_Nmax":
        return 10
    if o == "crash":
        return r.get("last_N")
    rows = r.get("per_N") or []
    return max((x.get("N", 0) for x in rows), default=r.get("N"))


def cell(r):
    o = r.get("outcome")
    if o == "proved":
        return f"proved N = {r['N']}"
    if o == "no_proof_le_Nmax":
        return "no proof ≤ 10"
    if o == "crash":
        return f"crash ({r.get('cause', '?')}) at N = {r.get('last_N')}"
    if o == "timeout":
        rows = r.get("per_N") or []
        n = max((x.get("N", 0) for x in rows), default=r.get("N"))
        return f"timeout at N = {n}"
    return o


def main():
    need = [os.path.join(HERE, f) for f in ("specs_B.jsonl", "specs_F.jsonl", "specs_R.jsonl", "bench.jsonl",
                                             os.path.join("inputs", "population_F.json"))] + [SIZES, A4]
    need += [os.path.join(HERE, "runs", n, "results.jsonl") for n, _, _ in RUNS]
    missing = [p for p in need if not os.path.exists(p)]
    if missing:
        print("report: missing data: " + ", ".join(os.path.relpath(p, ROOT) for p in missing) + " (the data is on tag m9-data; see eval/README.md)")
        return 1
    specs = {g: load(os.path.join(HERE, f"specs_{g}.jsonl")) for g in "BFR"}
    res = {}
    for n, g, _ in RUNS:
        rs = {r["key"]: r for r in load(os.path.join(HERE, "runs", n, "results.jsonl"))}
        lack = [s["key"] for s in specs[g] if s["key"] not in rs]
        if lack:
            print(f"report: run {n} lacks {len(lack)} results (first {lack[0]})"); return 1
        res[n] = rs
    sizes = {(r["point"], r["setting"]): r for r in load(SIZES) if "point" in r}
    want = [(s["key"], st) for g in "FR" for s in specs[g] for st in ("rwtrim", "rwtrimcases")]
    lack = [k for k in want if k not in sizes]
    if lack:
        print(f"report: the sizes lack {len(lack)} records (first {lack[0]})"); return 1
    a4 = {r["key"]: r for r in load(A4)}
    pop = json.load(open(os.path.join(HERE, "inputs", "population_F.json")))
    stops = []
    for n, _, _ in RUNS:
        p = os.path.join(HERE, "runs", n, "driver.jsonl")
        if os.path.exists(p):
            stops += [(n, d) for d in load(p) if "stop" in d]

    out = []
    w = out.append
    w("# 9b: family 1, the motive is the current goal (M9_PLAN 5.4)")
    w("")
    w("Written by `eval/m9b/report.py` from the data files of `eval/m9b/` and 9a-4's `eval/m9a4/runs/results.jsonl`. "
      "The design, the argument and its two fixes (amendment 6.5) are in NOTES.md (\"9b: family 1\").")
    w("")
    w("## The groups")
    w("")
    sz = pop["sizes"]
    w(f"- **Group B**: the benchmark `Test/MathBench.lean`, {len(specs['B'])} goals, in four settings.")
    w(f"- **Group F**: main-run goals accepted by the compiler and not proved in milestone 7, whose E5 obstacles all "
      f"lie in families 3A and 1 with at least one in family 1 (E5's own code, `m7-data` `eval/report.py`). "
      f"Population: Tier A {sz['A']['group_F']}, Tier B {sz['B']['group_F']} (family 1 alone: "
      f"{sz['A']['family_1_only'] + sz['B']['family_1_only']}); all of them are run, in the setting cases, iffEq, rewrite.")
    w(f"- **Group R**: 9a-4's {len(specs['R'])} specs, in 9a-4's settings with cases.")
    w("- Limits: milestone 7's, node bounds and exclusive pairs on, `rewriteTrim` at its default, N from 1 to 10.")
    w(f"- Stops: {len(stops)}." + ("" if not stops else " " + "; ".join(f"{n}: {d.get('key')}: {d.get('reason')}" for n, d in stops)))
    w("")
    # 1. outcomes
    w("## Outcomes per group and setting")
    w("")
    cols = [o for o in OUTCOMES if any(r.get("outcome") == o for rs in res.values() for r in rs.values())]
    w("| run | setting | runs | " + " | ".join(cols) + " |")
    w("| --- | --- | --- | " + " | ".join("---" for _ in cols) + " |")
    for n, g, desc in RUNS:
        c = Counter(res[n][s["key"]].get("outcome") for s in specs[g])
        w(f"| {n} | {desc} | {len(specs[g])} | " + " | ".join(str(c.get(o, 0)) for o in cols) + " |")
    w("")
    # 2. proved at N
    w("## Proved at N")
    w("")
    w("| run | " + " | ".join(f"N = {k}" for k in range(1, 11)) + " |")
    w("| --- | " + " | ".join("---" for _ in range(10)) + " |")
    for n, g, _ in RUNS:
        c = Counter(res[n][s["key"]]["N"] for s in specs[g] if res[n][s["key"]].get("outcome") == "proved")
        w(f"| {n} | " + " | ".join(str(c.get(k, 0)) for k in range(1, 11)) + " |")
    w("")
    # 3. rules used
    w("## Rules used by the proofs, by kind")
    w("")
    w("Nodes of the decoded proofs, summed over the proved runs; \"proofs with\" counts the proofs that use at least one. "
      "Nesting is the largest number of elimination nodes on one branch of a proof.")
    w("")
    w("| run | proved | " + " | ".join(ELIMS) + " | proofs with an elimination | nesting 2 or more | "
      + " | ".join(KINDS) + " | proofs with a generated rule | propext nodes |")
    w("| --- | --- | " + " | ".join("---" for _ in ELIMS) + " | --- | --- | " + " | ".join("---" for _ in KINDS) + " | --- | --- |")
    for n, g, _ in RUNS:
        pr = [res[n][s["key"]] for s in specs[g] if res[n][s["key"]].get("outcome") == "proved"]
        ec = Counter()
        rk = Counter()
        withE = nest = withR = pe = 0
        for r in pr:
            eu = r.get("elims_used") or {}
            for k, v in eu.items():
                ec[k] += v
            withE += bool(eu)
            nest += (r.get("elim_nesting") or 0) >= 2
            by = r.get("rules_used_by") or {}
            for k, rows in by.items():
                rk[k] += sum(rows.values())
            withR += bool(r.get("rules_used"))
            pe += r.get("propext_used") or 0
        w(f"| {n} | {len(pr)} | " + " | ".join(str(ec.get(k, 0)) for k in ELIMS) + f" | {withE} | {nest} | "
          + " | ".join(str(rk.get(k, 0)) for k in KINDS) + f" | {withR} | {pe} |")
    w("")
    # 4. the benchmark goal by goal
    w("## The benchmark, goal by goal")
    w("")
    w("Label: what the ordinary proof in `Test/MathBench.lean` needs beyond SPEC 2.2's class (written before any 9b code).")
    w("")
    w("| goal | area | label | " + " | ".join(n for n, g, _ in RUNS if g == "B") + " |")
    w("| --- | --- | --- | " + " | ".join("---" for n, g, _ in RUNS if g == "B") + " |")
    for s in specs["B"]:
        w(f"| `{s['id']}` | {s['area']} | {s['label']} | "
          + " | ".join(cell(res[n][s["key"]]) for n, g, _ in RUNS if g == "B") + " |")
    w("")
    w("Proved, by label:")
    w("")
    labels = ["neither", "cases", "rewrite", "both"]
    w("| label | goals | " + " | ".join(n for n, g, _ in RUNS if g == "B") + " |")
    w("| --- | --- | " + " | ".join("---" for n, g, _ in RUNS if g == "B") + " |")
    for lb in labels:
        ks = [s["key"] for s in specs["B"] if s["label"] == lb]
        w(f"| {lb} | {len(ks)} | " + " | ".join(str(sum(res[n][k].get("outcome") == "proved" for k in ks))
                                               for n, g, _ in RUNS if g == "B") + " |")
    w("")
    # 5. clauses added per family
    w("## Clauses added per family (countOnly, N = 5)")
    w("")
    w("Pooled over the specs of each group whose two encodings were measured (status ok in both); "
      "the setting without cases is 9a-4's (`rwtrim`), the setting with cases adds `cases` (`rwtrimcases`).")
    w("")
    for g in "FR":
        ok = [s["key"] for s in specs[g] if sizes[(s["key"], "rwtrim")].get("status") == "ok"
              and sizes[(s["key"], "rwtrimcases")].get("status") == "ok"]
        nok = len(specs[g]) - len(ok)
        fam0, fam1 = Counter(), Counter()
        for k in ok:
            for f, v in sizes[(k, "rwtrim")].get("families", {}).items():
                fam0[f] += v
            for f, v in sizes[(k, "rwtrimcases")].get("families", {}).items():
                fam1[f] += v
        t0, t1 = sum(fam0.values()), sum(fam1.values())
        w(f"**Group {g}**: {len(ok)} specs measured in both settings ({nok} not: a status other than ok in one).")
        w("")
        w("| family | without cases | with cases | added | ratio |")
        w("| --- | --- | --- | --- | --- |")
        fams = sorted(set(fam0) | set(fam1), key=lambda f: (int(f.split()[0]) if f.split()[0].isdigit() else 99, f))
        for f in fams:
            a, b = fam0.get(f, 0), fam1.get(f, 0)
            w(f"| {f} | {fmt(a)} | {fmt(b)} | {fmt(b - a)} | {(b / a):.3f} |" if a else f"| {f} | {fmt(a)} | {fmt(b)} | {fmt(b - a)} | – |")
        w(f"| **total** | {fmt(t0)} | {fmt(t1)} | {fmt(t1 - t0)} | {(t1 / t0 if t0 else 0):.3f} |")
        rat = sorted(sizes[(k, "rwtrimcases")]["clauses"] / sizes[(k, "rwtrim")]["clauses"] for k in ok
                     if sizes[(k, "rwtrim")].get("clauses"))
        if rat:
            w("")
            w(f"Per spec, clauses with cases over without: median {rat[len(rat) // 2]:.3f}, from {rat[0]:.3f} to {rat[-1]:.3f}.")
        w("")
    # 6. group R against 9a-4
    w("## Group R against 9a-4")
    w("")
    c = Counter()
    lines = []
    for s in specs["R"]:
        k = s["key"]
        o, r = a4[k], res["R"][k]
        po, pr = o.get("outcome") == "proved", r.get("outcome") == "proved"
        if po and pr:
            if r["N"] == o["N"]:
                c["proved in both, at the same N"] += 1
            elif r["N"] < o["N"]:
                c["proved in both, at a lower N"] += 1; lines.append(f"- `{k}`: N = {o['N']} in 9a-4, {r['N']} now")
            else:
                c["proved in both, at a higher N"] += 1; lines.append(f"- `{k}`: N = {o['N']} in 9a-4, {r['N']} now")
        elif po:
            c[f"proved in 9a-4, now {r.get('outcome')}"] += 1; lines.append(f"- `{k}`: proved at N = {o['N']} in 9a-4, now {cell(r)}")
        elif pr:
            c["proved now, not in 9a-4"] += 1; lines.append(f"- `{k}`: {cell(o)} in 9a-4, proved at N = {r['N']} now")
        else:
            same = o.get("outcome") == r.get("outcome")
            eo, er = end_N(o), end_N(r)
            at = "at the same N" if er == eo else "at a higher N" if er > eo else "at a lower N"
            c[f"not proved in either, {'same outcome' if same else 'outcome changed'}, ending {at}"] += 1
    w("| comparison | runs |")
    w("| --- | --- |")
    for k2 in sorted(c):
        w(f"| {k2} | {c[k2]} |")
    if lines:
        w("")
        w("The runs whose proof changed:")
        w("")
        out.extend(sorted(lines))
    w("")
    w("## Group F")
    w("")
    w("| goal | tier | E5 families | milestone 7 | now |")
    w("| --- | --- | --- | --- | --- |")
    popF = {p["key"]: p for p in load(os.path.join(HERE, "inputs", "population_F.jsonl"))}
    m7 = {r["key"]: r for r in load(os.path.join(HERE, "inputs", "final_m7_F.jsonl"))}
    for s in specs["F"]:
        k = s["key"]
        fams = ", ".join(sorted(set(popF[k]["families"])))
        w(f"| `{s['id']}` | {s['tier']} | {fams} | {cell(m7[k])} | {cell(res['F'][k])} |")
    w("")
    open(os.path.join(HERE, "EVAL9B.md"), "w").write("\n".join(out) + "\n")
    print(f"wrote eval/m9b/EVAL9B.md ({len(out)} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
