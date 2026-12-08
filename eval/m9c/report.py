#!/usr/bin/env python3
"""Milestone 9c (M9_PLAN 6.8, "The report"): eval/m9c/EVAL9C.md from the data files alone.

  python3 eval/m9c/report.py

Reads eval/m9c/specs_{B2,F2,B,R}.jsonl, eval/m9c/bench2.jsonl, eval/m9c/inputs/ (population_F2.json and .jsonl,
final_m7_F2.jsonl), the runs eval/m9c/runs/<part>/results.jsonl and driver.jsonl, the sizes
eval/m9c/sizes_N5/results.jsonl, and 9a-5's eval/m9a5/runs/strict_{B,R}/results.jsonl. The data guard: if any file is
missing, any part lacks a result for one of its specs, or the sizes lack a record, it prints what is missing and exits
1, writing nothing. The output depends only on the data (sorted everywhere, no times of day).
"""
import json, os, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
PARTS = [("B2_off", "B2", "every milestone 9 option off"), ("B2_ind", "B2", "induction"),
         ("B2_rwc", "B2", "iffEq, rewrite, cases"), ("B2_rwci", "B2", "iffEq, rewrite, cases, induction"),
         ("B2_rwcim", "B2", "iffEq, rewrite, cases, induction, rewriteMiddle"),
         ("F2", "F2", "iffEq, rewrite, cases, induction"),
         ("B", "B", "9b's B_all (iffEq, rewrite, cases) with induction"),
         ("R", "R", "9b's (iffEq, rewrite, cases) with induction")]
GROUPS = ["B2", "F2", "B", "R"]
OUTCOMES = ["proved", "no_proof_le_Nmax", "timeout", "crash", "limitation", "compile_error", "goal_rejected",
            "decoder_bug", "solver_error"]
ELIMS = ["Or.elim", "Exists.elim", "False.elim"]
KINDS = ["subst", "congr", "refl", "symm", "trans"]
SIZES = os.path.join(HERE, "sizes_N5", "results.jsonl")
SIZE_SETTINGS = ("rwtrimcases", "rwtrimcasesind")
STRICT = {"B": os.path.join(ROOT, "eval", "m9a5", "runs", "strict_B", "results.jsonl"),
          "R": os.path.join(ROOT, "eval", "m9a5", "runs", "strict_R", "results.jsonl")}


def load(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def fmt(n):
    return f"{n:,}"


def end_N(r):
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


def elim_kind(name):
    """An induction rule's name is `{eliminator}.{binder}`: case analysis for a cases eliminator, else induction."""
    elim = name.rsplit(".", 1)[0]
    return "case analysis" if elim.rsplit(".", 1)[-1] in ("casesOn", "casesAuxOn") else "induction"


def compare(ref, now, specs):
    c, lines = Counter(), []
    for s in specs:
        k = s["key"]
        o, r = ref[k], now[k]
        po, pr = o.get("outcome") == "proved", r.get("outcome") == "proved"
        if po and pr:
            if r["N"] == o["N"]:
                c["proved in both, at the same N"] += 1
            elif r["N"] < o["N"]:
                c["proved in both, at a lower N"] += 1; lines.append(f"- `{k}`: N = {o['N']} in 9a-5, {r['N']} now")
            else:
                c["proved in both, at a higher N"] += 1; lines.append(f"- `{k}`: N = {o['N']} in 9a-5, {r['N']} now")
        elif po:
            c[f"proved in 9a-5, now {r.get('outcome')}"] += 1
            lines.append(f"- `{k}`: proved at N = {o['N']} in 9a-5, now {cell(r)}")
        elif pr:
            c["proved now, not in 9a-5"] += 1; lines.append(f"- `{k}`: {cell(o)} in 9a-5, proved at N = {r['N']} now")
        else:
            same = o.get("outcome") == r.get("outcome")
            eo, er = end_N(o) or 0, end_N(r) or 0
            at = "at the same N" if er == eo else "at a higher N" if er > eo else "at a lower N"
            c[f"not proved in either, {'same outcome' if same else 'outcome changed'}, ending {at}"] += 1
    return c, sorted(lines)


def main():
    need = [os.path.join(HERE, f"specs_{g}.jsonl") for g in GROUPS] + \
        [os.path.join(HERE, f) for f in ("bench2.jsonl", os.path.join("inputs", "population_F2.json"),
                                         os.path.join("inputs", "population_F2.jsonl"),
                                         os.path.join("inputs", "final_m7_F2.jsonl"))] + [SIZES] + list(STRICT.values())
    need += [os.path.join(HERE, "runs", n, "results.jsonl") for n, _, _ in PARTS]
    missing = [p for p in need if not os.path.exists(p)]
    if missing:
        print("report: missing data: " + ", ".join(os.path.relpath(p, ROOT) for p in missing) + " (the data is on tag m9-data; see eval/README.md)")
        return 1
    specs = {g: load(os.path.join(HERE, f"specs_{g}.jsonl")) for g in GROUPS}
    res = {}
    for n, g, _ in PARTS:
        rs = {r["key"]: r for r in load(os.path.join(HERE, "runs", n, "results.jsonl"))}
        lack = [s["key"] for s in specs[g] if s["key"] not in rs]
        if lack:
            print(f"report: part {n} lacks {len(lack)} results (first {lack[0]})"); return 1
        res[n] = rs
    sizes = {(r["point"], r["setting"]): r for r in load(SIZES) if "point" in r}
    want = [(s["key"], st) for g in ("R", "F2") for s in specs[g] for st in SIZE_SETTINGS]
    lack = [k for k in want if k not in sizes]
    if lack:
        print(f"report: the sizes lack {len(lack)} records (first {lack[0]})"); return 1
    strict = {g: {r["key"]: r for r in load(p)} for g, p in STRICT.items()}
    for g in STRICT:
        lack = [s["key"] for s in specs[g] if s["key"] not in strict[g]]
        if lack:
            print(f"report: 9a-5's strict_{g} lacks {len(lack)} results"); return 1
    bench = {b["key"]: b for b in load(os.path.join(HERE, "bench2.jsonl"))}
    pop = json.load(open(os.path.join(HERE, "inputs", "population_F2.json")))
    popF = {p["key"]: p for p in load(os.path.join(HERE, "inputs", "population_F2.jsonl"))}
    m7 = {r["key"]: r for r in load(os.path.join(HERE, "inputs", "final_m7_F2.jsonl"))}
    stops = []
    for n, _, _ in PARTS:
        p = os.path.join(HERE, "runs", n, "driver.jsonl")
        if os.path.exists(p):
            stops += [(n, d) for d in load(p) if "stop" in d]

    out = []
    w = out.append
    w("# 9c: family 2, case analysis and structural induction on data (M9_PLAN 6.8, 6.9)")
    w("")
    w("Written by `eval/m9c/report.py` from the data files of `eval/m9c/` and 9a-5's `eval/m9a5/runs/strict_B` and "
      "`strict_R`. The design, the argument and its two fixes (amendment 6.9) are in NOTES.md (\"9c: family 2\").")
    w("")
    w("## The groups")
    w("")
    sz = pop["sizes"]
    w(f"- **Group B2**: the inductive benchmark `Test/MathBench2.lean`, {len(specs['B2'])} goals, in five settings.")
    w(f"- **Group F2**: main-run goals accepted by the compiler and not proved in milestone 7, whose E5 obstacles all "
      f"lie in families 3A, 1 and 2 with at least one in family 2 (E5's own code, `m7-data` `eval/report.py`). "
      f"Population: Tier A {sz['A']['group_F2']}, Tier B {sz['B']['group_F2']}; the sample is "
      f"{sum(s['group'] == 'F2_A' for s in specs['F2'])} of Tier A and {sum(s['group'] == 'F2_B' for s in specs['F2'])} "
      f"of Tier B.")
    w(f"- **Group B**: 9b's benchmark `Test/MathBench.lean`, {len(specs['B'])} goals, 9b's B_all setting with induction.")
    w(f"- **Group R**: 9b's {len(specs['R'])} specs, 9b's setting with induction.")
    w("- Limits: solver 20 s per call, N loop 120 s, watchdog 300 s, N from 1 to 10, memory cap 10 GB; node bounds, "
      "exclusive pairs and `rewriteTrim` on.")
    w(f"- Stops: {len(stops)}." + ("" if not stops else " " + "; ".join(f"{n}: {d.get('key')}: {d.get('reason')}" for n, d in stops)))
    w("")
    # 1. outcomes
    w("## Outcomes per group and setting")
    w("")
    cols = [o for o in OUTCOMES if any(r.get("outcome") == o for rs in res.values() for r in rs.values())]
    w("| part | setting | runs | " + " | ".join(cols) + " |")
    w("| --- | --- | ---: | " + " | ".join("---:" for _ in cols) + " |")
    for n, g, desc in PARTS:
        c = Counter(res[n][s["key"]].get("outcome") for s in specs[g])
        w(f"| {n} | {desc} | {len(specs[g])} | " + " | ".join(str(c.get(o, 0)) for o in cols) + " |")
    w("")
    w("## Proved at N")
    w("")
    w("| part | " + " | ".join(f"N = {k}" for k in range(1, 11)) + " |")
    w("| --- | " + " | ".join("---:" for _ in range(10)) + " |")
    for n, g, _ in PARTS:
        c = Counter(res[n][s["key"]]["N"] for s in specs[g] if res[n][s["key"]].get("outcome") == "proved")
        w(f"| {n} | " + " | ".join(str(c.get(k, 0)) for k in range(1, 11)) + " |")
    w("")
    # 2. rules used
    w("## Rules used by the proofs, by kind")
    w("")
    w("Nodes of the decoded proofs, summed over the proved runs; \"proofs with\" counts the proofs that use at least one. "
      "An induction rule is counted as case analysis when its eliminator is a `casesOn` (or `casesAuxOn`), and as "
      "induction otherwise. Nesting: the largest number of induction-rule nodes on one branch of a proof.")
    w("")
    w("| part | proved | induction | case analysis | proofs with a rule | induction hypotheses | rule nesting 2 or more | "
      + " | ".join(ELIMS) + " | " + " | ".join(KINDS) + " | proofs with a generated rule | propext nodes |")
    w("| --- | ---: | ---: | ---: | ---: | ---: | ---: | " + " | ".join("---:" for _ in ELIMS) + " | "
      + " | ".join("---:" for _ in KINDS) + " | ---: | ---: |")
    for n, g, _ in PARTS:
        pr = [res[n][s["key"]] for s in specs[g] if res[n][s["key"]].get("outcome") == "proved"]
        ik, ec, rk = Counter(), Counter(), Counter()
        withI = ih = nest = withR = pe = 0
        for r in pr:
            iu = r.get("induct_used") or []
            for x in iu:
                ik[elim_kind(x)] += 1
            withI += bool(iu)
            ih += r.get("ih_used") or 0
            nest += (r.get("induct_nesting") or 0) >= 2
            for k, v in (r.get("elims_used") or {}).items():
                ec[k] += v
            for k, rows in (r.get("rules_used_by") or {}).items():
                rk[k] += sum(rows.values())
            withR += bool(r.get("rules_used"))
            pe += r.get("propext_used") or 0
        w(f"| {n} | {len(pr)} | {ik.get('induction', 0)} | {ik.get('case analysis', 0)} | {withI} | {ih} | {nest} | "
          + " | ".join(str(ec.get(k, 0)) for k in ELIMS) + " | " + " | ".join(str(rk.get(k, 0)) for k in KINDS)
          + f" | {withR} | {pe} |")
    w("")
    w("Induction rules made (compilations that recorded them), and the binders left out by the candidate test, by reason:")
    w("")
    w("| part | runs with a rule | rules made | induction hypotheses made | binders left out |")
    w("| --- | ---: | ---: | ---: | ---: |")
    reasons = Counter()
    for n, g, _ in PARTS:
        rs = [res[n][s["key"]] for s in specs[g] if "induct_rules_total" in res[n][s["key"]]]
        lo = [x for r in rs for x in (r.get("induct_left_out") or [])]
        if n == "F2":
            for b, why in lo:
                reasons[why.split(" of ")[0] if why.startswith("the field") else why] += 1
        w(f"| {n} | {sum(1 for r in rs if r['induct_rules_total'])} | {sum(r['induct_rules_total'] for r in rs)} | "
          f"{sum(r.get('induct_ihs', 0) for r in rs)} | {len(lo)} |")
    if reasons:
        w("")
        w("Group F2's binders left out, by reason (the field's name and constructor elided):")
        w("")
        w("| reason | binders |")
        w("| --- | ---: |")
        for why, k in sorted(reasons.items(), key=lambda x: (-x[1], x[0])):
            w(f"| {why} | {k} |")
    w("")
    # 3. the benchmark goal by goal
    b2 = [n for n, g, _ in PARTS if g == "B2"]
    w("## The benchmark B2, goal by goal")
    w("")
    w("Label and hand count: from `eval/m9c/bench2.jsonl` (written with the benchmark, before any 9c code): what the "
      "ordinary proof needs beyond SPEC 2.2's class, and the number of nodes the hand proof would take.")
    w("")
    w("| goal | area | label | hand count | " + " | ".join(b2) + " |")
    w("| --- | --- | --- | ---: | " + " | ".join("---" for _ in b2) + " |")
    for s in specs["B2"]:
        b = bench[s["key"]]
        w(f"| `{s['id']}` | {s['area']} | {b['label']} | {b['count']} | " + " | ".join(cell(res[n][s["key"]]) for n in b2) + " |")
    w("")
    w("Proved, by area:")
    w("")
    areas = sorted({s["area"] for s in specs["B2"]})
    w("| area | goals | " + " | ".join(b2) + " |")
    w("| --- | ---: | " + " | ".join("---:" for _ in b2) + " |")
    for a in areas:
        ks = [s["key"] for s in specs["B2"] if s["area"] == a]
        w(f"| {a} | {len(ks)} | " + " | ".join(str(sum(res[n][k].get("outcome") == "proved" for k in ks)) for n in b2) + " |")
    w("")
    w("Proofs against the hand count (proved runs only): the found N below, at or above the hand count.")
    w("")
    w("| part | below | at | above |")
    w("| --- | ---: | ---: | ---: |")
    for n in b2:
        c = Counter()
        for s in specs["B2"]:
            r = res[n][s["key"]]
            if r.get("outcome") == "proved":
                h = bench[s["key"]]["count"]
                c["below" if r["N"] < h else "at" if r["N"] == h else "above"] += 1
        w(f"| {n} | {c['below']} | {c['at']} | {c['above']} |")
    w("")
    # 4. clauses added per family
    w("## Clauses added per family (countOnly, N = 5)")
    w("")
    w("Pooled over the specs of each group whose two encodings were measured (status ok in both); the setting without "
      "induction is 9b's `rwtrimcases` (iffEq, rewrite, rewriteTrim, cases), the setting with it adds `induction` "
      "(`rwtrimcasesind`).")
    w("")
    for g in ("R", "F2"):
        ok = [s["key"] for s in specs[g] if all(sizes[(s["key"], st)].get("status") == "ok" for st in SIZE_SETTINGS)]
        other = Counter(f"{st}: {sizes[(s['key'], st)].get('status')}" for s in specs[g] for st in SIZE_SETTINGS
                        if sizes[(s["key"], st)].get("status") != "ok")
        fam0, fam1 = Counter(), Counter()
        for k in ok:
            for f, v in sizes[(k, SIZE_SETTINGS[0])].get("families", {}).items():
                fam0[f] += v
            for f, v in sizes[(k, SIZE_SETTINGS[1])].get("families", {}).items():
                fam1[f] += v
        t0, t1 = sum(fam0.values()), sum(fam1.values())
        w(f"**Group {g}**: {len(ok)} of {len(specs[g])} specs measured in both settings."
          + ("" if not other else " Other statuses: " + ", ".join(f"{k} {v}" for k, v in sorted(other.items())) + "."))
        w("")
        w("| family | without induction | with induction | added | ratio |")
        w("| --- | ---: | ---: | ---: | ---: |")
        fams = sorted(set(fam0) | set(fam1), key=lambda f: (int(f.split()[0]) if f.split()[0].isdigit() else 99, f))
        for f in fams:
            a, b = fam0.get(f, 0), fam1.get(f, 0)
            w(f"| {f} | {fmt(a)} | {fmt(b)} | {fmt(b - a)} | " + (f"{b / a:.3f} |" if a else "– |"))
        w(f"| **total** | {fmt(t0)} | {fmt(t1)} | {fmt(t1 - t0)} | {(t1 / t0 if t0 else 0):.3f} |")
        rat = sorted(sizes[(k, SIZE_SETTINGS[1])]["clauses"] / sizes[(k, SIZE_SETTINGS[0])]["clauses"] for k in ok
                     if sizes[(k, SIZE_SETTINGS[0])].get("clauses"))
        if rat:
            w("")
            w(f"Per spec, clauses with induction over without: median {rat[len(rat) // 2]:.3f}, from {rat[0]:.3f} "
              f"to {rat[-1]:.3f}.")
        w("")
    # 5. groups B and R against 9a-5
    for g in ("B", "R"):
        w(f"## Group {g} against 9a-5's strict_{g}")
        w("")
        c, lines = compare(strict[g], res[g], specs[g])
        w("| comparison | runs |")
        w("| --- | ---: |")
        for k2 in sorted(c):
            w(f"| {k2} | {c[k2]} |")
        if lines:
            w("")
            w("The runs whose proof changed:")
            w("")
            out.extend(lines)
        w("")
    # 6. group F2
    w("## Group F2")
    w("")
    c = Counter(cell(res["F2"][s["key"]]).split(" ")[0] for s in specs["F2"])
    w("Outcomes by tier:")
    w("")
    w("| tier | goals | " + " | ".join(cols) + " |")
    w("| --- | ---: | " + " | ".join("---:" for _ in cols) + " |")
    for t in ("F2_A", "F2_B"):
        ks = [s["key"] for s in specs["F2"] if s["group"] == t]
        cc = Counter(res["F2"][k].get("outcome") for k in ks)
        w(f"| {t[-1]} | {len(ks)} | " + " | ".join(str(cc.get(o, 0)) for o in cols) + " |")
    w("")
    pr = [s for s in specs["F2"] if res["F2"][s["key"]].get("outcome") == "proved"]
    w(f"The proved goals ({len(pr)}):" if pr else "No goal of group F2 was proved.")
    w("")
    if pr:
        w("| goal | tier | E5 families | milestone 7 | now | induction rules used | elimination clauses | generated rules |")
        w("| --- | --- | --- | --- | --- | --- | --- | ---: |")
        for s in pr:
            k = s["key"]
            r = res["F2"][k]
            fams = ", ".join(sorted(set(popF[k]["families"])))
            iu = ", ".join(f"`{x}`" for x in r.get("induct_used") or []) or "–"
            eu = ", ".join(f"{a} {b}" for a, b in sorted((r.get("elims_used") or {}).items())) or "–"
            w(f"| `{s['id']}` | {s['tier']} | {fams} | {cell(m7[k])} | {cell(r)} | {iu} | {eu} | {len(r.get('rules_used') or [])} |")
        w("")
    open(os.path.join(HERE, "EVAL9C.md"), "w").write("\n".join(out) + "\n")
    print(f"wrote eval/m9c/EVAL9C.md ({len(out)} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
