#!/usr/bin/env python3
"""Milestone 9b-2 (M9_PLAN 6.12, 6.13, "The report"): eval/m9b2/EVAL9B2.md from the data files alone.

  python3 eval/m9b2/report.py

Reads eval/m9b2/specs_{B4,B,R}.jsonl, bench4.jsonl, sample_F3.tsv, inputs/population_F3.json and
inputs/classical_population.jsonl, the runs eval/m9b2/runs/<part>/results.jsonl and driver.jsonl, the sizes
eval/m9b2/sizes_N5/results.jsonl, and 9a-5's runs eval/m9a5/runs/{strict_B,strict_R}/results.jsonl. The data guard: if
any file is missing, any part lacks a result for one of its specs, or the sizes lack a record, it prints what is
missing and exits 1, writing nothing. The output depends only on the data (sorted everywhere, no times of day).
"""
import json, os, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
M9A5 = os.path.join(ROOT, "eval", "m9a5")
PARTS = [("B4_off", "B4", "every milestone 9 option off"),
         ("B4_bcc", "B4", "byContra, byCases"),
         ("B4_rwcbcc", "B4", "iffEq, rewrite, cases, byContra, byCases"),
         ("B4_rwcbcci", "B4", "iffEq, rewrite, cases, byContra, byCases, induction"),
         ("B", "B", "9b's B_all (iffEq, rewrite, cases) with byContra, byCases"),
         ("R", "R", "9b's R (iffEq, rewrite, cases) with byContra, byCases")]
GROUPS = ["B4", "B", "R"]
REF = {"B": "strict_B", "R": "strict_R"}   # 9a-5's same-machine runs
OUTCOMES = ["proved", "no_proof_le_Nmax", "timeout", "crash", "limitation", "compile_error", "goal_rejected",
            "decoder_bug", "solver_error"]
ELIMS = ["Or.elim", "Exists.elim", "False.elim"]
KINDS = ["subst", "congr", "refl", "symm", "trans"]
SIZES = os.path.join(HERE, "sizes_N5", "results.jsonl")
SIZE_SETTINGS = ("rwtrimcases", "rwtrimcasesbcc")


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
        return f"timeout at N = {end_N(r)}"
    return o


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


def dist(vals):
    """Median, quartiles and range of a list of numbers, as a string."""
    v = sorted(vals)
    if not v:
        return "–"
    q = lambda p: v[min(len(v) - 1, int(p * (len(v) - 1) + 0.5))]
    return f"median {q(0.5)}, quartiles {q(0.25)} and {q(0.75)}, from {v[0]} to {v[-1]}"


def main():
    need = [os.path.join(HERE, f"specs_{g}.jsonl") for g in GROUPS] + \
        [os.path.join(HERE, f) for f in ("bench4.jsonl", "sample_F3.tsv", "inputs/population_F3.json",
                                         "inputs/classical_population.jsonl", "profile_m9b_nested.txt")] + [SIZES] + \
        [os.path.join(M9A5, "runs", n, "results.jsonl") for n in REF.values()]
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
    ref = {}
    for g, n in REF.items():
        rs = {r["key"]: r for r in load(os.path.join(M9A5, "runs", n, "results.jsonl"))}
        lack = [s["key"] for s in specs[g] if s["key"] not in rs]
        if lack:
            print(f"report: 9a-5's {n} lacks {len(lack)} results"); return 1
        ref[g] = rs
    sizes = {(r["point"], r["setting"]): r for r in load(SIZES) if "point" in r}
    want = [(s["key"], st) for s in specs["R"] for st in SIZE_SETTINGS]
    lack = [k for k in want if k not in sizes]
    if lack:
        print(f"report: the sizes lack {len(lack)} records (first {lack[0]})"); return 1
    bench = {b["key"]: b for b in load(os.path.join(HERE, "bench4.jsonl"))}
    popF3 = json.load(open(os.path.join(HERE, "inputs", "population_F3.json")))
    clpop = load(os.path.join(HERE, "inputs", "classical_population.jsonl"))
    sampleF3 = [l for l in open(os.path.join(HERE, "sample_F3.tsv")) if l.strip()]
    stops = []
    for n, _, _ in PARTS:
        p = os.path.join(HERE, "runs", n, "driver.jsonl")
        if os.path.exists(p):
            stops += [(n, d) for d in load(p) if "stop" in d]

    out = []
    w = out.append
    w("# 9b-2: case splits on a proposition and proof by contradiction (M9_PLAN 6.12, 6.13)")
    w("")
    w("Written by `eval/m9b2/report.py` from the data files of `eval/m9b2/` and 9a-5's `eval/m9a5/runs/`. The design "
      "and the argument are in NOTES.md (\"9b-2\").")
    w("")
    w("## The groups")
    w("")
    w(f"- **Group B4**: the classical benchmark `Test/MathBench4.lean`, {len(specs['B4'])} goals, in four settings.")
    w(f"- **Group F3**: empty, no runs (the section below).")
    w(f"- **Group B**: 9b's benchmark, {len(specs['B'])} goals; **group R**: 9b's {len(specs['R'])} specs. Both against "
      "9a-5's same-machine strict runs (`strict_B`, `strict_R`: iffEq, rewrite, cases, rewriteTrim).")
    w("- Limits: solver 20 s per call, N loop 120 s, watchdog 300 s, N from 1 to 10, memory cap 10 GB; node bounds, "
      "exclusive pairs and `rewriteTrim` on.")
    w(f"- Stops: {len(stops)}." + ("" if not stops else " " + "; ".join(f"{n}: {d.get('key')}: {d.get('reason')}" for n, d in stops)))
    w("")
    # F3
    w("## Group F3: an empty population")
    w("")
    sz = popF3["sizes"]
    fam = popF3["classical_families"]
    w(f"6.12's group F3 is the main-run goals that the compiler accepted, not proved in milestone 7, whose E5 obstacles all "
      f"lie in families 3A, 1 and 2, with at least one classical constant. Computed with E5's own code (m7-data "
      f"`eval/report.py`), its population is **{sz['A']['group_F3']} in Tier A and {sz['B']['group_F3']} in Tier B**, "
      f"so the sample (`sample_F3.tsv`) has {len(sampleF3)} lines and the group has no runs (the owner's decision, "
      "6 December 2026: no substitute group).")
    w("")
    w("E5's families of the classical constants: " +
      ", ".join(f"`{c}` {fam[c]}" for c in sorted(fam)) + ".")
    w("")
    w("The population goals with a classical constant among their obstacles, whatever their other obstacles:")
    w("")
    w("| tier | population | with a classical constant | in F3 |")
    w("| --- | ---: | ---: | ---: |")
    for t in "AB":
        w(f"| {t} | {fmt(sz[t]['population'])} | {sum(1 for r in clpop if r['tier'] == t)} | {sz[t]['group_F3']} |")
    w("")
    w("Their classical constants (goals):")
    w("")
    w("| constant | Tier A | Tier B |")
    w("| --- | ---: | ---: |")
    cc = Counter((t, c) for r in clpop for t in [r["tier"]] for c in r["classical"])
    for c in sorted({c for _, c in cc}):
        w(f"| `{c}` | {cc.get(('A', c), 0)} | {cc.get(('B', c), 0)} |")
    w("")
    nout = Counter((r["tier"], min(len(r["out"]), 3)) for r in clpop)
    oo = Counter((r["tier"], x) for r in clpop for x in r["out"])
    w("Every one of them has an obstacle out of reach, other than the classical constants themselves "
      f"(goals with 1, 2, 3 or more: Tier A {nout.get(('A', 1), 0)}, {nout.get(('A', 2), 0)}, {nout.get(('A', 3), 0)}; "
      f"Tier B {nout.get(('B', 1), 0)}, {nout.get(('B', 2), 0)}, {nout.get(('B', 3), 0)}"
      + (f"; with none: Tier A {nout.get(('A', 0), 0)}, Tier B {nout.get(('B', 0), 0)}, each kept out by an "
         "out-of-reach classical constant" if nout.get(("A", 0)) or nout.get(("B", 0)) else "") + "). "
      "The out-of-reach obstacles in at least 5 goals:")
    w("")
    w("| obstacle | Tier A goals | Tier B goals |")
    w("| --- | ---: | ---: |")
    tot = Counter(x for (_, x) in oo.elements())
    for x in sorted((x for x in tot if tot[x] >= 5), key=lambda x: (-tot[x], x)):
        w(f"| `{x}` | {oo.get(('A', x), 0)} | {oo.get(('B', x), 0)} |")
    w("")
    # outcomes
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
    # rules used
    w("## Rules used by the proofs, by kind")
    w("")
    w("Nodes of the decoded proofs, summed over the proved runs. *Excluded middle*: elimination nodes of an "
      "excluded-middle clause (a split `p ∨ ¬p`); *byContra*: contradiction rules; *¬tgt*: uses of the hypothesis "
      "`¬tgt(g)` (each resumes g). The 9b eliminations exclude the excluded-middle splits.")
    w("")
    w("| part | proved | excluded middle | proofs with one | byContra | proofs with one | ¬tgt | " +
      " | ".join(ELIMS) + " | induction rules | " + " | ".join(KINDS) + " | proofs with a generated rule | propext nodes |")
    w("| --- | ---: | ---: | ---: | ---: | ---: | ---: | " + " | ".join("---:" for _ in ELIMS) + " | ---: | "
      + " | ".join("---:" for _ in KINDS) + " | ---: | ---: |")
    for n, g, _ in PARTS:
        pr = [res[n][s["key"]] for s in specs[g] if res[n][s["key"]].get("outcome") == "proved"]
        ec, rk = Counter(), Counter()
        em = withEm = co = withCo = nt = ind = withR = pe = 0
        for r in pr:
            e = r.get("em_used") or 0
            em += e; withEm += bool(e)
            c = r.get("contra_used") or 0
            co += c; withCo += bool(c)
            nt += r.get("not_tgt_used") or 0
            for kk, v in (r.get("elims_used") or {}).items():
                ec[kk] += v
            # with `cases`, 9b's `elims_used` counts the excluded-middle splits among the Or.elim nodes
            if "elims_used" in r:
                ec["Or.elim"] -= e
            ind += len(r.get("induct_used") or [])
            for kk, rows in (r.get("rules_used_by") or {}).items():
                rk[kk] += sum(rows.values())
            withR += bool(r.get("rules_used"))
            pe += r.get("propext_used") or 0
        w(f"| {n} | {len(pr)} | {em} | {withEm} | {co} | {withCo} | {nt} | "
          + " | ".join(str(ec.get(kk, 0)) for kk in ELIMS) + f" | {ind} | "
          + " | ".join(str(rk.get(kk, 0)) for kk in KINDS) + f" | {withR} | {pe} |")
    w("")
    # the benchmark goal by goal
    b4 = [n for n, g, _ in PARTS if g == "B4"]
    w("## The benchmark B4, goal by goal")
    w("")
    w("Label, hand count, split and candidate status: from `eval/m9b2/bench4.jsonl` (written with the benchmark, before "
      "any 9b-2 code).")
    w("")
    w("| goal | area | label | hand count | split (candidate) | " + " | ".join(b4) + " |")
    w("| --- | --- | --- | ---: | --- | " + " | ".join("---" for _ in b4) + " |")
    for s in specs["B4"]:
        b = bench[s["key"]]
        sp = "–" if b.get("split") is None else (f"`{b['split']}` (" + ("yes" if b.get("candidate") else
                                                  f"no: {b.get('candidate_reason')}") + ")")
        w(f"| `{s['id']}` | {s['area']} | {b['label']} | {b['count']} | {sp} | "
          + " | ".join(cell(res[n][s["key"]]) for n in b4) + " |")
    w("")
    w("Proved, by area:")
    w("")
    areas = sorted({s["area"] for s in specs["B4"]})
    w("| area | goals | " + " | ".join(b4) + " |")
    w("| --- | ---: | " + " | ".join("---:" for _ in b4) + " |")
    for a in areas:
        ks = [s["key"] for s in specs["B4"] if s["area"] == a]
        w(f"| {a} | {len(ks)} | " + " | ".join(str(sum(res[n][k].get("outcome") == "proved" for k in ks)) for n in b4) + " |")
    w("")
    w("Proofs against the hand count (proved runs only): the found N below, at or above the hand count.")
    w("")
    w("| part | below | at | above |")
    w("| --- | ---: | ---: | ---: |")
    for n in b4:
        c = Counter()
        for s in specs["B4"]:
            r = res[n][s["key"]]
            if r.get("outcome") == "proved":
                h = bench[s["key"]]["count"]
                c["below" if r["N"] < h else "at" if r["N"] == h else "above"] += 1
        w(f"| {n} | {c['below']} | {c['at']} | {c['above']} |")
    w("")
    # byCases candidates per spec
    w("## The byCases candidates per spec")
    w("")
    w("The number of excluded-middle clauses a compilation made (`em_candidates`), per spec, in the runs with `byCases`, "
      "and in the sizes of group R; and their scopes, summed.")
    w("")
    w("| where | specs | candidates per spec | global | local to a goal position | local to a case position | "
      "left out |")
    w("| --- | ---: | --- | ---: | ---: | ---: | ---: |")
    rows = [(n, [res[n][s["key"]] for s in specs[g]]) for n, g, _ in PARTS if n != "B4_off"]
    rows.append(("sizes R (rwtrimcasesbcc)", [sizes[(s["key"], SIZE_SETTINGS[1])] for s in specs["R"]]))
    for name, rs in rows:
        rs = [r for r in rs if "em_candidates" in r]
        sc = Counter()
        for r in rs:
            for kk, v in (r.get("em_scopes") or {}).items():
                sc[kk] += v
        lo = sum(len(r.get("em_left_out") or []) for r in rs)
        w(f"| {name} | {len(rs)} | {dist([r['em_candidates'] for r in rs])} | {sc.get('global', 0)} | "
          f"{sc.get('goal', 0)} | {sc.get('case', 0)} | {lo} |")
    why = Counter(wy for _, rs in rows for r in rs for _, wy in (r.get("em_left_out") or []))
    if why:
        w("")
        w("The candidates left out, by reason (summed over the rows above): " +
          "; ".join(f"{k} {v}" for k, v in sorted(why.items(), key=lambda kv: (-kv[1], kv[0]))) +
          ". A candidate whose expression mentions a hypothesis (a local proof, as in a dependent type) has no "
          "excluded-middle clause; an internal error is never a reason (it stops the compilation).")
    w("")
    w("Contradiction rules made per spec (`contra_rules`):")
    w("")
    w("| where | specs | rules per spec |")
    w("| --- | ---: | --- |")
    for name, rs in rows:
        rs = [r for r in rs if "contra_rules" in r]
        w(f"| {name} | {len(rs)} | {dist([r['contra_rules'] for r in rs])} |")
    w("")
    # clauses added per family
    w("## Clauses added per family (countOnly, N = 5, group R)")
    w("")
    w("Pooled over the specs measured in both settings (status ok in both): 9b's setting (`rwtrimcases`: iffEq, "
      "rewrite, rewriteTrim, cases) and 9b-2's (`rwtrimcasesbcc`: the same with byContra and byCases).")
    w("")
    ok = [s["key"] for s in specs["R"] if all(sizes[(s["key"], st)].get("status") == "ok" for st in SIZE_SETTINGS)]
    other = Counter(f"{st}: {sizes[(s['key'], st)].get('status')}" for s in specs["R"] for st in SIZE_SETTINGS
                    if sizes[(s["key"], st)].get("status") != "ok")
    fam0, fam1 = Counter(), Counter()
    for k in ok:
        for f, v in sizes[(k, SIZE_SETTINGS[0])].get("families", {}).items():
            fam0[f] += v
        for f, v in sizes[(k, SIZE_SETTINGS[1])].get("families", {}).items():
            fam1[f] += v
    t0, t1 = sum(fam0.values()), sum(fam1.values())
    w(f"{len(ok)} of {len(specs['R'])} specs measured in both settings." + ("" if not other else " Other statuses: " +
      ", ".join(f"{k} {v}" for k, v in sorted(other.items())) + "."))
    w("")
    w("| family | 9b | 9b-2 | added | ratio |")
    w("| --- | ---: | ---: | ---: | ---: |")
    fams = sorted(set(fam0) | set(fam1), key=lambda f: (int(f.split()[0]) if f.split()[0].isdigit() else 99, f))
    for f in fams:
        a, b = fam0.get(f, 0), fam1.get(f, 0)
        w(f"| {f} | {fmt(a)} | {fmt(b)} | {fmt(b - a)} | " + (f"{b / a:.3f} |" if a else "– |"))
    w(f"| **total** | {fmt(t0)} | {fmt(t1)} | {fmt(t1 - t0)} | {(t1 / t0 if t0 else 0):.3f} |")
    rat = sorted((sizes[(k, SIZE_SETTINGS[1])]["clauses"] / sizes[(k, SIZE_SETTINGS[0])]["clauses"], k) for k in ok
                 if sizes[(k, SIZE_SETTINGS[0])].get("clauses"))
    if rat:
        hi = rat[-1][1]
        w("")
        w(f"Per spec, clauses in 9b-2's setting over 9b's: median {rat[len(rat) // 2][0]:.3f}, from {rat[0][0]:.3f} "
          f"to {rat[-1][0]:.3f} (`{hi}`: {fmt(sizes[(hi, SIZE_SETTINGS[0])]['clauses'])} clauses in 9b's setting, "
          f"{fmt(sizes[(hi, SIZE_SETTINGS[1])]['clauses'])} in 9b-2's).")
    ee = [sum(1 for k in ok if sizes[(k, st)].get("early_exit")) for st in SIZE_SETTINGS]
    both = sum(1 for k in ok if all(sizes[(k, st)].get("early_exit") for st in SIZE_SETTINGS))
    w("")
    w(f"R1's early exit (s(root) > N, the CNF one unit clause): {ee[0]} specs in 9b's setting, {ee[1]} in 9b-2's "
      f"({both} in both). With the options s(root) can be lower, so the exit is lost (NOTES.md, \"9b-2\", step 6: "
      "the case of a split on the root target; R1's bound is per goal position, and stays sound, only weaker).")
    w("")
    # groups B and R against 9a-5
    for g in ("B", "R"):
        w(f"## Group {g} against 9a-5's {REF[g]}")
        w("")
        c, lines = compare(ref[g], res[g], specs[g])
        w("| comparison | runs |")
        w("| --- | ---: |")
        for k2 in sorted(c):
            w(f"| {k2} | {c[k2]} |")
        if lines:
            w("")
            w("The runs whose result changed:")
            w("")
            out.extend(lines)
        w("")
    # the profile of m9b_nested (the owner's request, 6 December 2026)
    w("## The cost of the options on one goal: M9Lean's `m9b_nested`")
    w("")
    w("`(A ∨ B) ∨ C → C ∨ B ∨ A` with `cases` at N = 9, the call of the Lean suite that ran out of 800000 heartbeats "
      "with both options on (NOTES.md, \"9b-2\", step 6; the suite now runs at 3200000). From "
      "`eval/m9b2/profile_m9b_nested.txt` (`Test/M9b2Profile.lean`: the tactic's steps, no heartbeat limit; "
      "heartbeats in thousands).")
    w("")
    prof, cur = {}, None
    for line in open(os.path.join(HERE, "profile_m9b_nested.txt")).read().splitlines():
        if line.startswith("== "):
            cur = "off" if "off" in line.split(":")[0] else "on"
            prof[cur] = {"outcome": line.split(": ", 1)[1]}
        elif cur and line.strip().startswith("compile "):
            for part in line.strip().split("; "):
                name, rest = part.split(" ", 1)
                ms, hb = rest.split(", ")
                prof[cur][name] = (int(ms.split()[0]), int(hb.split()[0]))
        elif cur and line.strip().startswith("forest: "):
            prof[cur]["forest"] = line.strip()[len("forest: "):]
        elif cur and line.strip().startswith("CNF: "):
            prof[cur]["cnf"] = line.strip()[len("CNF: "):]
        elif cur and line.startswith("    "):
            f, v = line.strip().rsplit(": ", 1)
            prof[cur].setdefault("fam", {})[f] = int(v)
    w("| | byCases, byContra off | on |")
    w("| --- | ---: | ---: |")
    w(f"| outcome | {prof['off']['outcome']} | {prof['on']['outcome']} |")
    for step in ("compile", "encode", "solve", "decode", "total"):
        a, b = prof["off"][step], prof["on"][step]
        w(f"| {step}: ms, heartbeats | {fmt(a[0])}, {fmt(a[1])} | {fmt(b[0])}, {fmt(b[1])} |")
    w(f"| forest | {prof['off']['forest']} | {prof['on']['forest']} |")
    w(f"| CNF | {prof['off']['cnf']} | {prof['on']['cnf']} |")
    for f in sorted(set(prof["off"].get("fam", {})) | set(prof["on"].get("fam", {})), key=lambda f: int(f.split()[0])):
        a, b = prof["off"].get("fam", {}).get(f), prof["on"].get("fam", {}).get(f)
        w(f"| family {f} | {fmt(a) if a is not None else '–'} | {fmt(b) if b is not None else '–'} |")
    w("")
    w("The encoding is most of the cost (decomposition, family 5, for the new atoms of the 7 candidates and the "
      "positions `F_g` of the 24 contradiction rules); the proof found is at the same N.")
    w("")
    open(os.path.join(HERE, "EVAL9B2.md"), "w").write("\n".join(out) + "\n")
    print(f"wrote eval/m9b2/EVAL9B2.md ({len(out)} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
