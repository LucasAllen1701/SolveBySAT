#!/usr/bin/env python3
"""Milestone 9, stage 9a-5 (M9_PLAN 6.7): eval/m9a5/SELECT.md from the data files alone.

  python3 eval/m9a5/report.py            writes eval/m9a5/SELECT.md
  python3 eval/m9a5/report.py --draft    prints the report to stdout with the runs' guard off (for checking a
                                         partial run); never writes SELECT.md

Reads, in eval/m9a5/: sweep/{before,after}/results.jsonl, sizes_fix/results.jsonl, selection/{keys,qualify}.jsonl
(qualify.json), sizes_N5/results.jsonl, diff/test_m9a5diff.txt, runs/<part>/{specs_full,results}.jsonl and
peaks.jsonl for the parts strict_B, strict_R, mid_B, mid_R; in eval/m9b/: specs_{B,F,R}.jsonl and
sizes_N5/results.jsonl; in eval/m9bm/: sizes_N5/results.jsonl and runs/lib_named/specs_full.jsonl. The data guard:
if any file is missing, the sweep or the invariant lacks a record, the sizes lack a record, or a part lacks a result
for one of its specs, it prints what is missing and exits 1, writing nothing. The output depends only on the data
(sorted everywhere, no times of day, no hash order).
"""
import json, os, statistics, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, os.path.join(ROOT, "Test"))
from eval_driver import m9a5_stop  # noqa: E402

B9 = os.path.join(ROOT, "eval", "m9b")
BM = os.path.join(ROOT, "eval", "m9bm")
SEL = os.path.join(HERE, "selection")
BASE = "nodeBounds,exclusivePairs,rewriteTrim"
RW = BASE + ",iffEq,rewrite"
RWC = BASE + ",iffEq,rewrite,cases"
A3C = "nodeBounds,exclusivePairs,iffEq,rewrite,cases"
VERSIONS = ["typed", "untyped", "reach"]
VARIANTS = ["strict"] + VERSIONS + ["liberal"]
KEY_PAIRS = [("B", "eval/m9b/specs_B.jsonl", RW), ("B", "eval/m9b/specs_B.jsonl", RWC),
             ("F", "eval/m9b/specs_F.jsonl", RW), ("F", "eval/m9b/specs_F.jsonl", RWC),
             ("R", "eval/m9b/specs_R.jsonl", RW), ("R", "eval/m9b/specs_R.jsonl", RWC),
             ("named", "eval/m9bm/runs/lib_named/specs_full.jsonl", A3C)]
GOALS = ["list_mem_singleton", "order_ge_or_lt_of_le", "A/Int.le_of_add_le_add_left", "A/Int.lt_add_of_sub_left_lt",
         "B/Option.choice_eq_some/9"]
GOAL_KEY = {"list_mem_singleton": ("B", "bench:list_mem_singleton"),
            "order_ge_or_lt_of_le": ("B", "bench:order_ge_or_lt_of_le"),
            "A/Int.le_of_add_le_add_left": ("R", "main:A/Int.le_of_add_le_add_left"),
            "A/Int.lt_add_of_sub_left_lt": ("R", "main:A/Int.lt_add_of_sub_left_lt"),
            "B/Option.choice_eq_some/9": ("R", "main:B/Option.choice_eq_some/9")}
PARTS = [("strict_B", "B", "strict"), ("strict_R", "R", "strict"), ("mid_B", "B", "mid"), ("mid_R", "R", "mid")]
STRICT_OF = {"mid_B": "strict_B", "mid_R": "strict_R"}
KINDS = ["subst", "congr", "refl", "symm", "trans"]
OUTCOMES = ["proved", "no proof ≤ 10", "solver timeout", "crash (oom)", "crash (watchdog)"]


def load(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def fmt(n):
    return f"{n:,}"


def med(xs):
    return statistics.median(xs) if xs else None


def table(head, rows):
    out = ["| " + " | ".join(head) + " |", "| " + " | ".join("---" for _ in head) + " |"]
    out += ["| " + " | ".join(str(c) for c in r) + " |" for r in rows]
    return out


def kind(r):
    o = r.get("outcome")
    if o == "proved":
        return "proved"
    if o == "no_proof_le_Nmax":
        return "no proof ≤ 10"
    if o == "timeout":
        return "solver timeout"
    if o == "crash":
        return f"crash ({r.get('cause', '?')})"
    return str(o)


def cell(r):
    if r is None:
        return "—"
    k = kind(r)
    if k == "proved":
        return f"proved N = {r['N']}"
    if k == "solver timeout":
        n = max((x.get("N", 0) for x in r.get("per_N") or []), default=r.get("N"))
        return f"timeout at N = {n}"
    if k.startswith("crash"):
        return f"{k} at N = {r.get('last_N')}"
    return k


def rule_sum(recs, field="rules"):
    c = Counter()
    for r in recs:
        for k, rows in (r.get(field) or {}).items():
            for row, n in rows.items():
                c[(k, row)] += n
    return c


def fam_sum(recs):
    c = Counter()
    for r in recs:
        for f, n in (r.get("families") or {}).items():
            c[f] += n
    return c


def fam_order(f):
    h = f.split()[0]
    return (int(h) if h.isdigit() else 99, f)


def rule_id(r):
    return (r["name"], r["kind"], r["row"], r["pos"], tuple(r["ctx"]), r["head"], tuple(r["prems"]),
            tuple(r["vars"]), r["local"])


def main(draft):
    miss = []
    need = [os.path.join(HERE, "sweep", "before", "results.jsonl"), os.path.join(HERE, "sweep", "after", "results.jsonl"),
            os.path.join(HERE, "sizes_fix", "results.jsonl"), os.path.join(SEL, "keys.jsonl"),
            os.path.join(SEL, "qualify.json"), os.path.join(HERE, "sizes_N5", "results.jsonl"),
            os.path.join(HERE, "diff", "test_m9a5diff.txt"), os.path.join(B9, "sizes_N5", "results.jsonl"),
            os.path.join(BM, "sizes_N5", "results.jsonl"), os.path.join(BM, "runs", "lib_named", "specs_full.jsonl")]
    need += [os.path.join(B9, f"specs_{g}.jsonl") for g in "BFR"]
    for p, *_ in PARTS:
        need += [os.path.join(HERE, "runs", p, f) for f in ("specs_full.jsonl", "results.jsonl")]
    for p in need:
        if not os.path.exists(p):
            miss.append(f"missing file {os.path.relpath(p, ROOT)}")
    if miss and not draft:
        print("report: " + "; ".join(miss) + " (the data is on tag m9-data; see eval/README.md)")
        return 1
    specs = {g: load(os.path.join(B9, f"specs_{g}.jsonl")) for g in "BFR"}

    # ---- sweep
    SB = {r["key"]: r for r in load(os.path.join(HERE, "sweep", "before", "results.jsonl"))}
    SA = {r["key"]: r for r in load(os.path.join(HERE, "sweep", "after", "results.jsonl"))}
    for k in sorted(set(SB) ^ set(SA)):
        miss.append(f"sweep: {k} only {'before' if k in SB else 'after'} the fix")
    # ---- invariant
    keys = {r["key"]: r for r in load(os.path.join(SEL, "keys.jsonl"))}
    for _, sp, fl in KEY_PAIRS:
        for s in load(os.path.join(ROOT, sp)):
            if f"{s['key']}|{fl}" not in keys:
                miss.append(f"keys: no record for {s['key']}|{fl}")
    # ---- sizes
    st = {(r["point"], r["setting"]): r for r in load(os.path.join(B9, "sizes_N5", "results.jsonl")) if "point" in r}
    lib = {(r["point"], r["setting"]): r for r in load(os.path.join(BM, "sizes_N5", "results.jsonl")) if "point" in r}
    fix = load(os.path.join(HERE, "sizes_fix", "results.jsonl"))
    lib.update({(r["point"], r["setting"]): r for r in fix})
    mid = {(r["point"], r["setting"]): r for r in load(os.path.join(HERE, "sizes_N5", "results.jsonl"))}
    for g in "FR":
        for s in specs[g]:
            for want in [(st, "rwtrimcases"), (lib, "rwtrimcaseslib")] + [(mid, "rwtrimcasesmid" + v) for v in VERSIONS]:
                if (s["key"], want[1]) not in want[0]:
                    miss.append(f"sizes: no record for {s['key']}|{want[1]}")
    # ---- runs
    res, pspecs = {}, {}
    for p, g, _ in PARTS:
        d = os.path.join(HERE, "runs", p)
        pspecs[p] = load(os.path.join(d, "specs_full.jsonl")) if os.path.exists(os.path.join(d, "specs_full.jsonl")) else []
        res[p] = {r["key"]: r for r in load(os.path.join(d, "results.jsonl"))} if os.path.exists(
            os.path.join(d, "results.jsonl")) else {}
        if [s["key"] for s in pspecs[p]] != [s["key"] for s in specs[g]]:
            miss.append(f"runs: {p}'s specs are not group {g}'s")
        lack = [s["key"] for s in specs[g] if s["key"] not in res[p]]
        if lack:
            miss.append(f"runs: {p} lacks {len(lack)} results (first {lack[0]})")
    if miss:
        if not draft:
            print("report: the data is incomplete:\n" + "\n".join(f"- {m}" for m in miss[:40]))
            return 1
        print("<!-- draft: " + "; ".join(miss[:10]) + " -->")

    L = ["# 9a-5: selection breadth (M9_PLAN 6.7)", "",
         "Written by `eval/m9a5/report.py` from the data files in `eval/m9a5/` (and 9b's and 9b-m's specs and sizes). "
         "Every run and every size here is on the new machine (i7-3930K, 15 GiB) at the 10 GB cap, with milestone 7's "
         "limits (solver 20 s per call, N loop 120 s, watchdog 300 s, N from 1 to 10), except 9b's strict sizes, whose "
         "clause counts do not depend on the machine.", ""]

    # ================= 1. the fix and the sweep
    L += ["## 1. The fix to the liberal variant, and the sweep", "",
          "The liberal variant makes no rule at an occurrence whose context has a bound variable whose binder is outside "
          "the context. The sweep compiled, without solving, every spec of 9a-3, 9b and 9b-m in every setting it was run "
          "in, with the code before the fix and after it, and compared the rules made (name, key, context, row, compiled "
          "clause), the rules dropped and the rules trimmed.", ""]
    by_fl, diffs, failed, extra = {}, [], [], []
    for k in sorted(SB):
        b, a = SB[k], SA.get(k)
        if a is None:
            continue
        c = by_fl.setdefault(b["flags"], [0, 0, 0, 0])
        c[0] += 1
        c[1] += b["status"] == "ok"
        c[2] += a["status"] == "ok"
        if b["status"] != "ok":
            failed.append((k, b, a))
            continue
        if a["status"] != "ok":
            diffs.append(k)
            continue
        c[3] += len(b["rules"])
        if ([rule_id(r) for r in b["rules"]] != [rule_id(r) for r in a["rules"]] or b["dropped"] != a["dropped"]
                or b["trimmed"] != a["trimmed"]):
            diffs.append(k)
        if b["liberal_extra_total"] != a["liberal_extra_total"]:
            extra.append((k, b["liberal_extra_total"], a["liberal_extra_total"]))
    L += table(["flags", "specs", "compiled before", "compiled after", "rules compared"],
               [[f"`{fl}`", *c] for fl, c in sorted(by_fl.items())])
    nok = sum(1 for k in SB if SB[k]["status"] == "ok" and k in SA)
    L += ["", f"- Compilations compared where compilation succeeded before: {nok}; **differences: {len(diffs)}**."]
    L += [f"- Failed to compile before the fix: {len(failed)}."]
    for k, b, a in failed:
        L += [f"  - `{k}`: before, {b['status']}; after, {a['status']}"
              + (f" with {len(a['rules'])} rules." if a["status"] == "ok" else ".")]
    L += [f"- The count `liberal_extra_total` (liberal candidates outside strict selection) changed for {len(extra)} "
          f"compilations, of {len({k.split('|', 1)[0] for k, _, _ in extra})} spec(s): "
          + ", ".join(f"`{k}` {x} → {y}" for k, x, y in extra) + "."]
    for r in sorted(fix, key=lambda r: r["key"]):
        s = st.get((r["point"], "rwtrimcases"))
        L += [f"- The liberal sizes of `{r['point']}` again (`{r['setting']}`, N = {r['N']}): {fmt(r['clauses'])} "
              f"clauses, {fmt(r.get('vars', 0)) if 'vars' in r else '—'} variables, {r.get('rules_total')} rules kept, "
              f"peak {r.get('hwm_mb')} MB" + (f"; strict, {fmt(s['clauses'])} clauses." if s else ".")]
    L += [""]

    # ================= 2. the invariant
    L += ["## 2. The invariant", "",
          "strict ⊆ `typed` ⊆ `untyped` ⊆ `reach` ⊆ liberal (fixed), by key, before trimming, on the keys selected "
          "and on the keys of the rules built (the equality core included).", ""]
    rows, ies, viol = [], 0, []
    for grp, sp, fl in KEY_PAIRS:
        ss = load(os.path.join(ROOT, sp))
        ok = vs = vb = 0
        for s in ss:
            r = keys.get(f"{s['key']}|{fl}")
            if r is None:
                continue
            ies += sum(1 for v in VARIANTS if r[v]["status"] == "internal_error")
            if any(r[v]["status"] != "ok" for v in VARIANTS):
                continue
            ok += 1
            for field in ("selected", "built"):
                sets = [set(r[v][field]) for v in VARIANTS]
                for i in range(len(VARIANTS) - 1):
                    if not sets[i] <= sets[i + 1]:
                        viol.append((r["key"], field, VARIANTS[i], VARIANTS[i + 1]))
                        if field == "selected":
                            vs += 1
                        else:
                            vb += 1
        rows.append([grp, f"`{fl}`", len(ss), ok, vs, vb])
    L += table(["group", "flags", "specs", "compiled in all five", "violations (selected)", "violations (built)"], rows)
    L += ["", f"- {sum(r[2] for r in rows)} records; internal errors {ies}; violations {len(viol)}."]
    sizes_sel = Counter()
    for grp, sp, fl in KEY_PAIRS:
        if grp not in "FR" or fl != RWC:
            continue
        for s in load(os.path.join(ROOT, sp)):
            r = keys.get(f"{s['key']}|{fl}")
            if r and all(r[v]["status"] == "ok" for v in VARIANTS):
                for v in VARIANTS:
                    sizes_sel[(grp, v)] += len(r[v]["selected"])
    L += ["- Keys selected, before building and trimming, summed over the specs (9b's setting with `cases`):", ""]
    L += table(["group"] + VARIANTS, [[g] + [sizes_sel[(g, v)] for v in VARIANTS] for g in "FR"])
    L += [""]

    # ================= 3. qualification
    q = load(os.path.join(SEL, "qualify.json"))
    L += ["## 3. Qualification and the choice", "",
          "A goal qualifies for a version if every rule (by key, the equality core included) of one of its recorded "
          "liberal proofs is among the version's rules before trimming, for that proof's spec and setting; failing "
          "that, if its one run with the version is proved at or below the liberal proof's N. Keys of each proof "
          "missing from each variant:", ""]
    rows = []
    for r in sorted(q, key=lambda r: (GOALS.index(r["goal"]), r["part"])):
        rows.append([r["goal"], r["part"], r["N"], len(r["keys_used"])]
                    + [len(r["missing"][v]) for v in VARIANTS])
    L += table(["goal", "proof (9b-m part)", "N", "keys used"] + [f"missing, {v}" for v in VARIANTS], rows)
    qual = {}
    for g in GOALS:
        for v in VERSIONS:
            qual[(g, v)] = any(not r["missing"][v] for r in q if r["goal"] == g)
    chosen = next((v for v in VERSIONS if all(qual[(g, v)] for g in GOALS)), None)
    nrun = sum(1 for g in GOALS for v in VERSIONS if not qual[(g, v)])
    L += ["", f"Qualification by the check (pairs of goal and version that fail it and need a run: {nrun}):", ""]
    L += table(["goal"] + VERSIONS, [[g] + ["yes" if qual[(g, v)] else "no" for v in VERSIONS] for g in GOALS])
    L += ["", f"**The choice, by 6.7's rule: `{chosen}`.**" if chosen else "**No version qualifies: stop.**", ""]
    L += ["The keys each proof uses that strict selection lacks:", ""]
    for r in sorted(q, key=lambda r: (GOALS.index(r["goal"]), r["part"])):
        L += [f"- {r['goal']} ({r['part']}): " + ", ".join(f"`{k}`" for k in sorted(r["missing"]["strict"]))]
    L += [""]

    # ================= 4. sizes
    L += ["## 4. Sizes at N = 5, per version (`countOnly`)", "",
          "On every spec of groups F and R, 9b's setting with `cases` (`rwtrimcases`); each version is the same with "
          "`rewriteMiddle` and that version (`rwtrimcasesmid<version>`). Strict is 9b's `rwtrimcases`, liberal 9b-m's "
          "`rwtrimcaseslib` with section 1's record for the one spec that failed before the fix. Rules are those kept "
          "after trimming; \"made\" is before trimming.", ""]
    rows, frows, rrows = [], {}, []
    ies_sz = Counter()
    for g in "FR":
        ks = [s["key"] for s in specs[g]]
        S = [st.get((k, "rwtrimcases")) for k in ks]
        Li = [lib.get((k, "rwtrimcaseslib")) for k in ks]
        cols = {"strict": S, "liberal": Li}
        for v in VERSIONS:
            cols[v] = [mid.get((k, "rwtrimcasesmid" + v)) for k in ks]
        for v, rs in cols.items():
            ies_sz[v] += sum(1 for r in rs if r and r.get("status") == "internal_error")
        good = [i for i in range(len(ks)) if all(cols[v][i] and "clauses" in cols[v][i] for v in VARIANTS)]
        cs = sum(S[i]["clauses"] for i in good)
        cl = sum(Li[i]["clauses"] for i in good)
        for v in VARIANTS:
            rs = [cols[v][i] for i in good]
            c = sum(r["clauses"] for r in rs)
            pers = [cols[v][i]["clauses"] / S[i]["clauses"] for i in good]
            perl = [cols[v][i]["clauses"] / Li[i]["clauses"] for i in good]
            rows.append([g, v, len(good), fmt(c), f"{c / cs:.3f}", f"{med(pers):.3f}", f"{max(pers):.3f}",
                         sum(1 for x in pers if x > 10), f"{c / cl:.3f}", f"{med(perl):.3f}",
                         sum(1 for x in pers if x < 1), sum(1 for x in perl if x > 1),
                         sum(r.get("rules_total", 0) for r in rs), sum(r.get("rules_made_total", 0) for r in rs),
                         max(r.get("hwm_mb", 0) for r in rs)])
            frows[(g, v)] = fam_sum(rs)
            rsum = rule_sum(rs)
            for kk in KINDS:
                for row in sorted({rw for (k2, rw) in rsum if k2 == kk}):
                    rrows.append((g, kk, row, v, rsum[(kk, row)]))
    L += table(["group", "variant", "specs", "clauses", "/ strict, pooled", "/ strict, median", "/ strict, max",
                "specs over 10× strict", "/ liberal, pooled", "/ liberal, median", "specs below strict",
                "specs above liberal", "rules kept", "rules made", "max peak MB"], rows)
    L += ["", "- Internal errors in the sizes: " + ", ".join(f"{v} {ies_sz[v]}" for v in VARIANTS) + ".", "",
          "Clauses by family, pooled over the specs measured, with the ratio to strict:", ""]
    fams = sorted({f for c in frows.values() for f in c}, key=fam_order)
    fr = []
    for f in fams:
        line = [f]
        for g in "FR":
            base = frows[(g, "strict")].get(f, 0)
            for v in VARIANTS:
                n = frows[(g, v)].get(f, 0)
                line.append(fmt(n) if v == "strict" else (f"{n / base:.2f}" if base else ("—" if not n else "new")))
        fr.append(line)
    L += table(["family"] + [f"{g} {v}" for g in "FR" for v in VARIANTS], fr)
    L += ["", "Rules kept after trimming, by kind and row, summed over the specs:", ""]
    rk = {}
    for g, kk, row, v, n in rrows:
        rk.setdefault((g, kk, row), {})[v] = n
    L += table(["group", "kind", "row"] + VARIANTS,
               [[g, kk, row] + [rk[(g, kk, row)].get(v, 0) for v in VARIANTS]
                for (g, kk, row) in sorted(rk, key=lambda x: (x[0], KINDS.index(x[1]), x[2]))])
    inv = [(g, kk, row) for (g, kk, row), d in sorted(rk.items())
           if any(d.get(VARIANTS[i], 0) > d.get(VARIANTS[i + 1], 0) for i in range(len(VARIANTS) - 1))]
    L += ["", f"- Rows where a narrower variant keeps more rules than a wider one after trimming: {len(inv)}"
          + (" (" + ", ".join(f"{g} {kk} {row}" for g, kk, row in inv) + ")" if inv else "")
          + ". Trimming leaves out a rule that another rule of the same set duplicates or covers, so a wider set can "
          "leave out more; the invariant of section 2 is on the rules before trimming.", ""]

    # ================= 5. the runs
    L += [f"## 5. The runs: `{chosen}` against strict selection, on this machine", "",
          "strict_B and strict_R: groups B and R with `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases` "
          "(9b's B_all and R settings), the same-machine baseline. mid_B and mid_R: the same with `rewriteMiddle` "
          f"(`{chosen}`). 10 GB, one run per shard of 50, stop rules on (exit 14).", ""]
    rows = []
    for p, g, _ in PARTS:
        rs = [res[p][s["key"]] for s in specs[g] if s["key"] in res[p]]
        c = Counter(kind(r) for r in rs)
        other = sorted(set(c) - set(OUTCOMES))
        rows.append([p, len(rs)] + [c.get(o, 0) for o in OUTCOMES] + [", ".join(f"{o} {c[o]}" for o in other) or "0"])
    L += table(["part", "results"] + OUTCOMES + ["other"], rows)
    # stop rules again
    nstop, nchk = 0, 0
    stops = []
    for p, g, mode in PARTS:
        ref = res.get(STRICT_OF.get(p), {})
        for k in sorted(res[p]):
            exp = {"key": k, "mode": mode}
            if mode == "mid":
                exp["ref"] = ref.get(k)
            nchk += 1
            m = m9a5_stop(exp, res[p][k])
            if m:
                stops.append((p, k, m))
    nstop = len(stops)
    L += ["", f"- The stop rules, checked again over every result (each mid result against the same spec's strict "
          f"result): {nchk} results, **{nstop} stops**."]
    for p, k, m in stops:
        L += [f"  - STOP {p} `{k}`: {m}"]
    # peaks
    pk = []
    for p, g, _ in PARTS:
        pp = os.path.join(HERE, "runs", p, "peaks.jsonl")
        if os.path.exists(pp):
            vals = [x.get("peak_mb") for x in load(pp) if x.get("peak_mb") is not None]
            if vals:
                pk.append(f"{p} {max(vals):,} MB")
    if pk:
        L += ["- The largest `memory.peak` of a shard's slice, per part: " + ", ".join(pk) + "."]
    L += [""]
    for g in "BR":
        sp, mp = f"strict_{g}", f"mid_{g}"
        ks = [s["key"] for s in specs[g] if s["key"] in res[sp] and s["key"] in res[mp]]
        tr = Counter((kind(res[sp][k]), kind(res[mp][k])) for k in ks)
        L += [f"Group {g}: outcome with strict selection (rows) against `{chosen}` (columns), {len(ks)} specs:", ""]
        ko = sorted({a for a, _ in tr} | {b for _, b in tr}, key=lambda x: (OUTCOMES.index(x) if x in OUTCOMES else 99, x))
        L += table(["strict \\ " + str(chosen)] + ko, [[a] + [tr.get((a, b), 0) for b in ko] for a in ko])
        both = [k for k in ks if kind(res[sp][k]) == kind(res[mp][k]) == "proved"]
        lower = [k for k in both if res[mp][k]["N"] < res[sp][k]["N"]]
        higher = [k for k in both if res[mp][k]["N"] > res[sp][k]["N"]]
        L += ["", f"- Proved by both: {len(both)}; at a lower N with `{chosen}`: {len(lower)}; at a higher N: "
              f"{len(higher)}; at the same N: {len(both) - len(lower) - len(higher)}."]
        sol = [(res[sp][k].get("total_ms"), res[mp][k].get("total_ms")) for k in both]
        sol = [(a, b) for a, b in sol if a and b]
        if sol:
            L += [f"- Total time of a run proved by both, `{chosen}` over strict: median "
                  f"{med([b / a for a, b in sol]):.2f}, pooled {sum(b for _, b in sol) / sum(a for a, _ in sol):.2f}."]
        same_kind = [k for k in ks if kind(res[sp][k]) == kind(res[mp][k]) and cell(res[sp][k]) != cell(res[mp][k])]

        def last_n(r):
            return int(cell(r).rsplit("= ", 1)[1])
        earlier = sum(1 for k in same_kind if last_n(res[mp][k]) < last_n(res[sp][k]))
        later = len(same_kind) - earlier
        L += [f"- Same outcome class, at a different N (a solver timeout or a crash, each at its last N): "
              f"{len(same_kind)} specs, {earlier} at a lower N with `{chosen}`, {later} at a higher N."]
        diff = [k for k in ks if kind(res[sp][k]) != kind(res[mp][k])]
        L += [f"- Specs whose outcome class differs: {len(diff)}"
              + (" (proved by one variant only: " + ", ".join(
                  f"{n} by {v}" for v, n in ((chosen, sum(1 for k in diff if kind(res[mp][k]) == "proved")),
                                             ("strict", sum(1 for k in diff if kind(res[sp][k]) == "proved")))) + ")"
                 if diff else "") + ":", ""]
        if diff:
            L += table(["spec", "strict", str(chosen), "rules used by the middle proof (each use)"],
                       [[f"`{k}`", cell(res[sp][k]), cell(res[mp][k]),
                         ", ".join(f"`{x}`" for x in res[mp][k].get("rules_used") or []) or "—"] for k in diff])
            L += [""]
    L += ["### The five goals proved only with the liberal variant in 9b-m", ""]
    rows = []
    for gl in GOALS:
        g, k = GOAL_KEY[gl]
        s, m = res[f"strict_{g}"].get(k), res[f"mid_{g}"].get(k)
        libN = min((r["N"] for r in q if r["goal"] == gl), default=None)
        rows.append([gl, g, libN, cell(s), cell(m),
                     ", ".join(f"`{x}`" for x in (m or {}).get("rules_used") or []) or "—"])
    L += table(["goal", "group", "liberal N (9b-m)", "strict (here)", f"{chosen} (here)",
                f"rules used by the {chosen} proof (each use)"], rows)
    L += [""]

    # ================= 6. random forests
    L += ["## 6. Random forests: each version against the liberal variant", "",
          "From `diff/test_m9a5diff.txt` (`test_m9a5diff 600 4`): the differentials, encoder against reference prover, "
          "with each version's rules, and, reported rather than tested, how often the reference prover with the "
          "liberal rules finds a proof at a lower N (≤ 5).", ""]
    for line in open(os.path.join(HERE, "diff", "test_m9a5diff.txt")):
        line = line.rstrip("\n")
        if line.startswith("PASS differential") or line.startswith("PASS strict ⊆") or line.startswith("reported:") \
                or line.startswith("FAIL"):
            L += [f"- {line}"]
    nh = sum(1 for l in open(os.path.join(HERE, "diff", "test_m9a5diff.txt")) if l.startswith("PASS hand"))
    nm = sum(1 for l in open(os.path.join(HERE, "diff", "test_m9a5diff.txt")) if l.startswith("PASS mutation"))
    nf = sum(1 for l in open(os.path.join(HERE, "diff", "test_m9a5diff.txt")) if l.startswith("FAIL"))
    L += [f"- Hand-made forests: {nh} assertions passed, {nm} mutation checks caught, {nf} failures.", ""]

    text = "\n".join(L) + "\n"
    if draft:
        sys.stdout.write(text)
        return 0
    open(os.path.join(HERE, "SELECT.md"), "w").write(text)
    print(f"wrote eval/m9a5/SELECT.md ({len(L)} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main("--draft" in sys.argv[1:]))
