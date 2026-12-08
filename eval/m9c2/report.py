#!/usr/bin/env python3
"""Milestone 9c-2 (M9_PLAN 6.10, "The report"): eval/m9c2/EVAL9C2.md from the data files alone.

  python3 eval/m9c2/report.py

Reads eval/m9c2/specs_{B3,F2,B2,R}.jsonl, bench3.jsonl, shapetest_F2.tsv, the runs eval/m9c2/runs/<part>/results.jsonl
and driver.jsonl, the sizes eval/m9c2/sizes_N5/results.jsonl, 9c's runs eval/m9c/runs/{B2_rwci,R,F2}/results.jsonl, and
9c's inputs eval/m9c/inputs/population_F2.jsonl and final_m7_F2.jsonl. The data guard: if any file is missing, any part
lacks a result for one of its specs, or the sizes lack a record, it prints what is missing and exits 1, writing nothing.
The first evaluation, stopped and set aside (M9_PLAN 6.11), is read from git history (FIRST_DATA, FIRST_LOG).
The output depends only on the data (sorted everywhere, no times of day).
"""
import json, os, subprocess, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
M9C = os.path.join(ROOT, "eval", "m9c")
PARTS = [("B3_off", "B3", "every milestone 9 option off"),
         ("B3_ind", "B3", "induction, inductionUsing, inductionProofFields"),
         ("B3_rwci", "B3", "iffEq, rewrite, cases, induction, inductionUsing, inductionProofFields"),
         ("F2", "F2", "9c's (iffEq, rewrite, cases, induction) with inductionUsing, inductionProofFields"),
         ("B2", "B2", "9c's B2_rwci (iffEq, rewrite, cases, induction) with inductionProofFields"),
         ("R", "R", "9c's (iffEq, rewrite, cases, induction) with inductionProofFields")]
GROUPS = ["B3", "F2", "B2", "R"]
REF = {"F2": "F2", "B2": "B2_rwci", "R": "R"}   # 9c's run of the same group
OUTCOMES = ["proved", "no_proof_le_Nmax", "timeout", "crash", "limitation", "compile_error", "goal_rejected",
            "decoder_bug", "solver_error"]
ELIMS = ["Or.elim", "Exists.elim", "False.elim"]
KINDS = ["subst", "congr", "refl", "symm", "trans"]
SIZES = os.path.join(HERE, "sizes_N5", "results.jsonl")
SIZE_SETTINGS = ("rwtrimcasesind", "rwtrimcasesindpf")
# the first evaluation, stopped and set aside (M9_PLAN 6.11): its runs and its driver log, in git history
FIRST_DATA, FIRST_LOG = "b8e0506", "f248556"


def git_show(rev, path):
    p = subprocess.run(["git", "show", f"{rev}:{path}"], cwd=ROOT, capture_output=True, text=True)
    return p.stdout if p.returncode == 0 else None


def first_evaluation():
    """The first evaluation's record counts per part and its stop line, from git history (None if unavailable)."""
    out = {}
    for n, _, _ in PARTS:
        t = git_show(FIRST_DATA, f"eval/m9c2/runs/{n}/results.jsonl")
        if t is None:
            return None
        out[n] = sum(1 for l in t.splitlines() if l.strip())
    log = git_show(FIRST_LOG, "eval/m9c2/full_driver.log")
    stop = [l for l in (log or "").splitlines() if l.startswith("STOP: ")]
    if len(stop) != 1:
        return None
    line = stop[0][len("STOP: "):].replace("`", "'")
    out["stop"] = line.split("\\n")[0] + (" …" if "\\n" in line else "")
    return out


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


def principle(rule):
    """An induction rule's name is `{principle}.{binder}`."""
    return rule.rsplit(".", 1)[0]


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
                c["proved in both, at a lower N"] += 1; lines.append(f"- `{k}`: N = {o['N']} in 9c, {r['N']} now")
            else:
                c["proved in both, at a higher N"] += 1; lines.append(f"- `{k}`: N = {o['N']} in 9c, {r['N']} now")
        elif po:
            c[f"proved in 9c, now {r.get('outcome')}"] += 1
            lines.append(f"- `{k}`: proved at N = {o['N']} in 9c, now {cell(r)}")
        elif pr:
            c["proved now, not in 9c"] += 1; lines.append(f"- `{k}`: {cell(o)} in 9c, proved at N = {r['N']} now")
        else:
            same = o.get("outcome") == r.get("outcome")
            eo, er = end_N(o) or 0, end_N(r) or 0
            at = "at the same N" if er == eo else "at a higher N" if er > eo else "at a lower N"
            c[f"not proved in either, {'same outcome' if same else 'outcome changed'}, ending {at}"] += 1
    return c, sorted(lines)


def main():
    need = [os.path.join(HERE, f"specs_{g}.jsonl") for g in GROUPS] + \
        [os.path.join(HERE, f) for f in ("bench3.jsonl", "shapetest_F2.tsv")] + [SIZES] + \
        [os.path.join(M9C, "runs", n, "results.jsonl") for n in REF.values()] + \
        [os.path.join(M9C, "inputs", f) for f in ("population_F2.jsonl", "final_m7_F2.jsonl")]
    need += [os.path.join(HERE, "runs", n, "results.jsonl") for n, _, _ in PARTS]
    missing = [p for p in need if not os.path.exists(p)]
    if missing:
        print("report: missing data: " + ", ".join(os.path.relpath(p, ROOT) for p in missing) + " (the data is on tag m9-data; see eval/README.md)")
        return 1
    first = first_evaluation()
    if first is None:
        print(f"report: missing data: the first evaluation in git history ({FIRST_DATA}, {FIRST_LOG}) (the data is on tag m9-data; see eval/README.md)")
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
        rs = {r["key"]: r for r in load(os.path.join(M9C, "runs", n, "results.jsonl"))}
        lack = [s["key"] for s in specs[g] if s["key"] not in rs]
        if lack:
            print(f"report: 9c's {n} lacks {len(lack)} results"); return 1
        ref[g] = rs
    sizes = {(r["point"], r["setting"]): r for r in load(SIZES) if "point" in r}
    want = [(s["key"], st) for g in ("R", "F2") for s in specs[g] for st in SIZE_SETTINGS]
    lack = [k for k in want if k not in sizes]
    if lack:
        print(f"report: the sizes lack {len(lack)} records (first {lack[0]})"); return 1
    bench = {b["key"]: b for b in load(os.path.join(HERE, "bench3.jsonl"))}
    shape = [l.rstrip("\n").split("\t", 2) for l in open(os.path.join(HERE, "shapetest_F2.tsv")) if l.strip()]
    popF = {p["key"]: p for p in load(os.path.join(M9C, "inputs", "population_F2.jsonl"))}
    m7 = {r["key"]: r for r in load(os.path.join(M9C, "inputs", "final_m7_F2.jsonl"))}
    using = {s["key"]: s.get("using") or [] for g in GROUPS for s in specs[g]}
    stops = []
    for n, _, _ in PARTS:
        p = os.path.join(HERE, "runs", n, "driver.jsonl")
        if os.path.exists(p):
            stops += [(n, d) for d in load(p) if "stop" in d]

    out = []
    w = out.append
    w("# 9c-2: listed induction principles and types with proof fields (M9_PLAN 6.10)")
    w("")
    w("Written by `eval/m9c2/report.py` from the data files of `eval/m9c2/` and 9c's `eval/m9c/runs/` and "
      "`eval/m9c/inputs/`. The design and the argument are in NOTES.md (\"9c-2\").")
    w("")
    w("## The first evaluation, stopped (M9_PLAN 6.11)")
    w("")
    w(f"- A first run of step 7 stopped in group F2 after {first['F2']} of {len(specs['F2'])} goals (the pilot, and the "
      f"full B3 parts, {first['B3_off']}, {first['B3_ind']} and {first['B3_rwci']} records): `STOP: "
      f"{first['stop']}`.")
    w("- The cause: with `inductionProofFields`, the instance binder `inst : Lean.Grind.Field α` became a candidate, and "
      "its case hypotheses (from the constructor's proof fields, `≠` among them) were compiled without SPEC 4.1's "
      "preprocessing, so a rewrite rule made for an `Ne` atom did not match its compiled statement; and the driver had "
      "no name for stop 17 (it exited 1). The fix (6.11, decisions 1 to 3): case hypotheses are preprocessed, an "
      "instance gets no case analysis on its proof fields, stop 17 is named. NOTES.md, \"9c-2: a stop in step 7, its "
      "cause and the fix\".")
    w(f"- Its data is set aside and stays in git history: `eval/m9c2/runs/` at `{FIRST_DATA}`, its driver log to the "
      f"stop at `{FIRST_LOG}`. Everything below is the evaluation redone from the pilot after the fix, with the same "
      "specs, settings and limits.")
    w("")
    w("## The groups")
    w("")
    w(f"- **Group B3**: the third benchmark `Test/MathBench3.lean`, {len(specs['B3'])} goals, in three settings; "
      "`inductionUsing` is each goal's listed principles.")
    w(f"- **Group F2**: 9c's {len(specs['F2'])} goals, unchanged; `inductionUsing` is each goal's family 2 obstacles that "
      f"pass the shape test ({sum(1 for s in specs['F2'] if s.get('using'))} goals have at least one).")
    w(f"- **Group B2**: 9c's inductive benchmark, {len(specs['B2'])} goals. **Group R**: 9c's {len(specs['R'])} specs.")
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
    w("Nodes of the decoded proofs, summed over the proved runs. An induction rule is *listed* when its principle is in "
      "the goal's `inductionUsing`, and *default* (9c's rule) otherwise. Case hypotheses: those from a principle's minor "
      "premises and from proof fields.")
    w("")
    w("| part | proved | default rules | listed rules | proofs with a listed rule | induction hypotheses | "
      "case hypotheses | " + " | ".join(ELIMS) + " | " + " | ".join(KINDS) + " | proofs with a generated rule | "
      "propext nodes |")
    w("| --- | ---: | ---: | ---: | ---: | ---: | ---: | " + " | ".join("---:" for _ in ELIMS) + " | "
      + " | ".join("---:" for _ in KINDS) + " | ---: | ---: |")
    byName = Counter()
    for n, g, _ in PARTS:
        pr = [(s["key"], res[n][s["key"]]) for s in specs[g] if res[n][s["key"]].get("outcome") == "proved"]
        ec, rk = Counter(), Counter()
        dflt = lst = withL = ih = mh = withR = pe = 0
        for k, r in pr:
            iu = r.get("induct_used") or []
            ls = [x for x in iu if principle(x) in using[k]]
            for x in ls:
                byName[(n, principle(x))] += 1
            lst += len(ls)
            dflt += len(iu) - len(ls)
            withL += bool(ls)
            ih += r.get("ih_used") or 0
            mh += r.get("minor_hyps_used") or 0
            for kk, v in (r.get("elims_used") or {}).items():
                ec[kk] += v
            for kk, rows in (r.get("rules_used_by") or {}).items():
                rk[kk] += sum(rows.values())
            withR += bool(r.get("rules_used"))
            pe += r.get("propext_used") or 0
        w(f"| {n} | {len(pr)} | {dflt} | {lst} | {withL} | {ih} | {mh} | "
          + " | ".join(str(ec.get(kk, 0)) for kk in ELIMS) + " | " + " | ".join(str(rk.get(kk, 0)) for kk in KINDS)
          + f" | {withR} | {pe} |")
    w("")
    w("The listed principles used, by name (nodes):")
    w("")
    if byName:
        w("| part | principle | nodes |")
        w("| --- | --- | ---: |")
        order = {n: i for i, (n, _, _) in enumerate(PARTS)}
        for (n, p), v in sorted(byName.items(), key=lambda x: (order[x[0][0]], x[0][1])):
            w(f"| {n} | `{p}` | {v} |")
    else:
        w("None.")
    w("")
    w("Induction rules made (compilations that recorded them), listed rules left out as covered, and case hypotheses "
      "made:")
    w("")
    w("| part | runs with a rule | rules made | listed rules left out (covered) | induction hypotheses made | "
      "case hypotheses made |")
    w("| --- | ---: | ---: | ---: | ---: | ---: |")
    covered = Counter()
    for n, g, _ in PARTS:
        rs = [res[n][s["key"]] for s in specs[g] if "induct_rules_total" in res[n][s["key"]]]
        cv = [x for r in rs for x in (r.get("induct_covered") or [])]
        for a, b in cv:
            covered[(n, principle(a), principle(b))] += 1
        w(f"| {n} | {sum(1 for r in rs if r['induct_rules_total'])} | {sum(r['induct_rules_total'] for r in rs)} | "
          f"{len(cv)} | {sum(r.get('induct_ihs', 0) for r in rs)} | {sum(r.get('minor_hyps', 0) for r in rs)} |")
    if covered:
        w("")
        w("Listed rules left out, by principle and the rule that covers them:")
        w("")
        w("| part | listed principle | covered by | rules |")
        w("| --- | --- | --- | ---: |")
        order = {n: i for i, (n, _, _) in enumerate(PARTS)}
        for (n, a, b), v in sorted(covered.items(), key=lambda x: (order[x[0][0]], x[0][1], x[0][2])):
            w(f"| {n} | `{a}` | `{b}` | {v} |")
    w("")
    # 3. the benchmark goal by goal
    b3 = [n for n, g, _ in PARTS if g == "B3"]
    w("## The benchmark B3, goal by goal")
    w("")
    w("Label, listed principles and hand count: from `eval/m9c2/bench3.jsonl` (written with the benchmark, before any "
      "9c-2 code).")
    w("")
    w("| goal | area | label | listed | hand count | " + " | ".join(b3) + " |")
    w("| --- | --- | --- | --- | ---: | " + " | ".join("---" for _ in b3) + " |")
    for s in specs["B3"]:
        b = bench[s["key"]]
        u = ", ".join(f"`{x}`" for x in b["U"]) or "–"
        w(f"| `{s['id']}` | {s['area']} | {b['label']} | {u} | {b['count']} | "
          + " | ".join(cell(res[n][s["key"]]) for n in b3) + " |")
    w("")
    w("Proved, by area:")
    w("")
    areas = sorted({s["area"] for s in specs["B3"]})
    w("| area | goals | " + " | ".join(b3) + " |")
    w("| --- | ---: | " + " | ".join("---:" for _ in b3) + " |")
    for a in areas:
        ks = [s["key"] for s in specs["B3"] if s["area"] == a]
        w(f"| {a} | {len(ks)} | " + " | ".join(str(sum(res[n][k].get("outcome") == "proved" for k in ks)) for n in b3) + " |")
    w("")
    w("Proofs against the hand count (proved runs only): the found N below, at or above the hand count.")
    w("")
    w("| part | below | at | above |")
    w("| --- | ---: | ---: | ---: |")
    for n in b3:
        c = Counter()
        for s in specs["B3"]:
            r = res[n][s["key"]]
            if r.get("outcome") == "proved":
                h = bench[s["key"]]["count"]
                c["below" if r["N"] < h else "at" if r["N"] == h else "above"] += 1
        w(f"| {n} | {c['below']} | {c['at']} | {c['above']} |")
    w("")
    # 4. principles accepted and rejected
    w("## The principles, accepted and rejected by the shape test")
    w("")
    rejB3 = Counter((p, why) for n in b3 for s in specs["B3"] for p, why in (res[n][s["key"]].get("principles_rejected") or []))
    listedB3 = sorted({x for s in specs["B3"] for x in s.get("using") or []})
    w(f"**Group B3**: {len(listedB3)} principles listed; "
      + (f"{len(set(p for p, _ in rejB3))} rejected." if rejB3 else "every one accepted (no run recorded a rejection)."))
    for (p, why), v in sorted(rejB3.items()):
        w(f"- `{p}`: {why} ({v} runs)")
    w("")
    acc = [x for x in shape if x[1] == "accepted"]
    rej = [x for x in shape if x[1] == "rejected"]
    nGoals = Counter(o for s in specs["F2"] for o in {o for o, f in zip(popF[s["key"]]["obstacles"],
                                                                        popF[s["key"]]["families"]) if f == "2"})
    w(f"**Group F2's family 2 obstacles** (`shapetest_F2.tsv`): {len(shape)}, of which {len(acc)} accepted and "
      f"{len(rej)} rejected. Goals: the F2 goals that have the obstacle.")
    w("")
    w("| obstacle | goals | verdict | type of the motive's domain, or the reason |")
    w("| --- | ---: | --- | --- |")
    for nme, v, why in sorted(shape, key=lambda x: (x[1], x[0])):
        w(f"| `{nme}` | {nGoals.get(nme, 0)} | {v} | {why} |")
    w("")
    w("Rejections by reason:")
    w("")
    w("| reason | obstacles |")
    w("| --- | ---: |")
    for why, v in sorted(Counter(x[2] for x in rej).items(), key=lambda x: (-x[1], x[0])):
        w(f"| {why} | {v} |")
    w("")
    # 5. clauses added per family
    w("## Clauses added per family (countOnly, N = 5)")
    w("")
    w("Pooled over the specs of each group measured in both settings (status ok in both): 9c's setting "
      "(`rwtrimcasesind`: iffEq, rewrite, rewriteTrim, cases, induction) and 9c-2's (`rwtrimcasesindpf`: the same with "
      "inductionProofFields, and each spec's `using` as inductionUsing).")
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
        same = sum(1 for k in ok if sizes[(k, SIZE_SETTINGS[0])]["clauses"] == sizes[(k, SIZE_SETTINGS[1])]["clauses"])
        w(f"**Group {g}**: {len(ok)} of {len(specs[g])} specs measured in both settings; {same} with the same number "
          "of clauses in both." + ("" if not other else " Other statuses: " +
                                    ", ".join(f"{k} {v}" for k, v in sorted(other.items())) + "."))
        w("")
        w("| family | 9c | 9c-2 | added | ratio |")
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
            w(f"Per spec, clauses in 9c-2's setting over 9c's: median {rat[len(rat) // 2]:.3f}, from {rat[0]:.3f} "
              f"to {rat[-1]:.3f}.")
        w("")
    # 6. groups B2, R and F2 against 9c
    for g in ("B2", "R", "F2"):
        w(f"## Group {g} against 9c's {REF[g]}")
        w("")
        c, lines = compare(ref[g], res[g], specs[g])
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
    # 7. group F2's proved goals
    w("## Group F2: the proved goals")
    w("")
    pr = [s for s in specs["F2"] if res["F2"][s["key"]].get("outcome") == "proved"]
    w(f"{len(pr)} goals proved." if pr else "No goal of group F2 was proved.")
    w("")
    if pr:
        w("| goal | tier | milestone 7 | 9c | now | induction rules used | case hypotheses | elimination clauses | "
          "generated rules |")
        w("| --- | --- | --- | --- | --- | --- | ---: | --- | ---: |")
        for s in pr:
            k = s["key"]
            r = res["F2"][k]
            iu = ", ".join(f"`{x}`" for x in r.get("induct_used") or []) or "–"
            eu = ", ".join(f"{a} {b}" for a, b in sorted((r.get("elims_used") or {}).items())) or "–"
            w(f"| `{s['id']}` | {s['tier']} | {cell(m7[k])} | {cell(ref['F2'][k])} | {cell(r)} | {iu} | "
              f"{r.get('minor_hyps_used') or 0} | {eu} | {len(r.get('rules_used') or [])} |")
        w("")
    open(os.path.join(HERE, "EVAL9C2.md"), "w").write("\n".join(out) + "\n")
    print(f"wrote eval/m9c2/EVAL9C2.md ({len(out)} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
