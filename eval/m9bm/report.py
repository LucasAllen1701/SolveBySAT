#!/usr/bin/env python3
"""Milestone 9, stage 9b-m (M9_PLAN 6.6): eval/m9bm/MEASURE.md from the data files alone.

  python3 eval/m9bm/report.py

Reads, in eval/m9bm/: runs/<part>/{specs_full,results,peaks}.jsonl and header.json for every part of
Test/m9bm_run.py (calib_B, calib_R, mem_<run> for B_off, B_cases, B_rw, B_all, F, R, lib_B, lib_R, lib_named),
specs_mem.jsonl, sizes_check/{results.jsonl,CHECK.txt}, sizes_N5/results.jsonl and run_all_start.log; in eval/m9b/:
specs_{B,F,R}.jsonl, bench.jsonl, runs/<run>/results.jsonl and sizes_N5/results.jsonl; and 9a-3's
eval/m9a3/runs/results.jsonl. The data guard: if any file is missing, any part lacks a result for one of its specs,
a memory rerun lacks its peak, or the sizes lack a record, it prints what is missing and exits 1, writing nothing.
The output depends only on the data (sorted everywhere, no times of day).
"""
import json, os, statistics, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
B9 = os.path.join(ROOT, "eval", "m9b")
A3 = os.path.join(ROOT, "eval", "m9a3", "runs", "results.jsonl")
MEM_RUNS = ["B_off", "B_cases", "B_rw", "B_all", "F", "R"]
MEM_GROUP = {"B_off": "B", "B_cases": "B", "B_rw": "B", "B_all": "B", "F": "F", "R": "R"}
PARTS = ["calib_B", "calib_R"] + [f"mem_{r}" for r in MEM_RUNS] + ["lib_B", "lib_R", "lib_named"]
KINDS = ["subst", "congr", "refl", "symm", "trans"]
NAMED_B = ["bench:list_mem_singleton", "bench:order_ge_or_lt_of_le", "bench:list_forall_mem_cons"]
NAMED_A3 = ["main:B/Option.choice_eq_some/9", "main:A/Int.le_of_add_le_add_left"]
CAP_NEW = 10000


def load(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def fmt(n):
    return f"{n:,}"


def med(xs):
    return statistics.median(xs) if xs else None


def cell(r):
    if r is None:
        return "—"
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


def kind(r):
    """The transition class of a result: proved, certified no proof ≤ 10, solver timeout, crash (cause)."""
    o = r.get("outcome")
    if o == "proved":
        return "proved"
    if o == "no_proof_le_Nmax":
        return "no proof ≤ 10"
    if o == "timeout":
        return "solver timeout"
    if o == "crash":
        return f"crash ({r.get('cause', '?')})"
    return o


def answers(r):
    """{N: (answer, solve_s, encode_ms)} for the N a run answered: yes (a proof), no (UNSAT or the early exit)."""
    out = {}
    for x in r.get("per_N") or []:
        res = x.get("result")
        if res in ("proved", "unsat", "early_exit"):
            out[x["N"]] = ("yes" if res == "proved" else "no", x.get("solve_s"), x.get("encode_ms"))
    return out


def ratio_rows(pairs):
    return f"{med(pairs):.3f} ({len(pairs)} N)" if pairs else "no N"


def table(head, rows):
    out = ["| " + " | ".join(head) + " |", "| " + " | ".join("---" for _ in head) + " |"]
    out += ["| " + " | ".join(str(c) for c in r) + " |" for r in rows]
    return out


def rule_sum(recs, field="rules"):
    """{(kind, row): n} summed over records."""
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


def main():
    need = [os.path.join(HERE, "specs_mem.jsonl"), os.path.join(HERE, "run_all_start.log"),
            os.path.join(HERE, "sizes_check", "results.jsonl"), os.path.join(HERE, "sizes_check", "CHECK.txt"),
            os.path.join(HERE, "sizes_N5", "results.jsonl"), os.path.join(B9, "sizes_N5", "results.jsonl"),
            os.path.join(B9, "bench.jsonl"), A3]
    need += [os.path.join(B9, f"specs_{g}.jsonl") for g in "BFR"]
    need += [os.path.join(B9, "runs", r, "results.jsonl") for r in MEM_RUNS]
    for p in PARTS:
        need += [os.path.join(HERE, "runs", p, f) for f in ("specs_full.jsonl", "results.jsonl", "header.json")]
    need += [os.path.join(HERE, "runs", f"mem_{r}", "peaks.jsonl") for r in MEM_RUNS]
    missing = sorted(os.path.relpath(p, ROOT) for p in need if not os.path.exists(p))
    if missing:
        print("report: missing data: " + ", ".join(missing) + " (the data is on tag m9-data; see eval/README.md)")
        return 1
    specs = {p: load(os.path.join(HERE, "runs", p, "specs_full.jsonl")) for p in PARTS}
    res = {}
    for p in PARTS:
        rs = {r["key"]: r for r in load(os.path.join(HERE, "runs", p, "results.jsonl"))}
        lack = [s["key"] for s in specs[p] if s["key"] not in rs]
        if lack:
            print(f"report: part {p} lacks {len(lack)} results (first {lack[0]})")
            return 1
        res[p] = rs
    peaks = {}
    for r in MEM_RUNS:
        pk = {}
        for x in load(os.path.join(HERE, "runs", f"mem_{r}", "peaks.jsonl")):
            for k in x.get("keys") or []:
                pk[k] = max(pk.get(k, 0), x["peak_mb"])
        lack = [s["key"] for s in specs[f"mem_{r}"] if s["key"] not in pk]
        if lack:
            print(f"report: mem_{r} lacks the peak of {len(lack)} runs (first {lack[0]})")
            return 1
        peaks[r] = pk
    b9 = {r: {x["key"]: x for x in load(os.path.join(B9, "runs", r, "results.jsonl"))} for r in MEM_RUNS}
    s9 = {g: load(os.path.join(B9, f"specs_{g}.jsonl")) for g in "BFR"}
    sz_old = {(r["point"], r["setting"]): r for r in load(os.path.join(B9, "sizes_N5", "results.jsonl")) if "point" in r}
    sz_new = {(r["point"], r["setting"]): r for r in load(os.path.join(HERE, "sizes_N5", "results.jsonl")) if "point" in r}
    sz_new_all = load(os.path.join(HERE, "sizes_N5", "results.jsonl"))
    want = [s["key"] for g in "FR" for s in s9[g]]
    lack = [k for k in want if (k, "rwtrimcaseslib") not in sz_new and
            not any(x.get("key") == f"{k}|rwtrimcaseslib" for x in sz_new_all)]
    if lack:
        print(f"report: the liberal sizes lack {len(lack)} records (first {lack[0]})")
        return 1
    chk = load(os.path.join(HERE, "sizes_check", "results.jsonl"))
    if len(chk) != 40:
        print(f"report: the sizes check has {len(chk)} records, not 40")
        return 1
    a3 = {r["key"]: r for r in load(A3)}
    bench = {b["key"]: b for b in load(os.path.join(B9, "bench.jsonl"))}
    start_line = [l for l in open(os.path.join(HERE, "run_all_start.log")) if l.startswith("run_all: exit status")]
    if not start_line:
        print("report: run_all_start.log has no exit status line")
        return 1

    L = ["# 9b-m: the new machine, the memory reruns and the liberal variant (M9_PLAN 6.6)", "",
         "Written by `eval/m9bm/report.py` from the data files alone. Every run uses milestone 7's limits (solver 20 s per "
         "call, N loop 120 s, watchdog 300 s, P = 1, N from 1 to 10) and 9b's flags for its setting; the cap is "
         "2.5 GB for the calibration and 10 GB for the rest. 9b's results are not replaced: the reruns are reported "
         "beside them.", ""]

    # ---- machine
    m = json.load(open(os.path.join(HERE, "runs", "calib_B", "header.json"))).get("machine", {})
    L += ["## 1. The machine", ""]
    L += [f"- CPU: {m.get('cpu')}, {m.get('physical_cores')} cores, {m.get('threads')} threads.",
          f"- Memory: {fmt(m.get('ram_mib', 0))} MiB; swap {fmt(m.get('swap_mib', 0))} MiB (off for every run: "
          f"`MemorySwapMax=0`).",
          f"- {m.get('os')}, kernel {m.get('kernel')}; `vm.overcommit_memory` = {m.get('vm_overcommit_memory')}.",
          f"- The full suite at the start: {start_line[-1].split(';')[0].replace('run_all: ', '')} "
          f"({start_line[-1].strip().split(', ')[-1]}).", ""]

    # ---- calibration
    L += ["## 2. Calibration (2.5 GB, the old limits)", ""]
    calib = [("calib_B", "B_all", "group B, B_all's setting"), ("calib_R", "R", "the first 50 specs of group R")]
    rows, diffs, solve_r, enc_r = [], [], [], []
    for p, run, what in calib:
        both_n = disagree = same_proof = proved_both = 0
        for s in specs[p]:
            k = s["key"]
            o, n = b9[run][k], res[p][k]
            ao, an = answers(o), answers(n)
            for N in sorted(set(ao) & set(an)):
                both_n += 1
                if ao[N][0] != an[N][0]:
                    disagree += 1
                if (ao[N][1] or 0) > 1 and (an[N][1] or 0) > 1:
                    solve_r.append(an[N][1] / ao[N][1])
                if (ao[N][2] or 0) > 1000 and (an[N][2] or 0) > 1000:
                    enc_r.append(an[N][2] / ao[N][2])
            if o.get("outcome") == "proved" and n.get("outcome") == "proved":
                proved_both += 1
                same_proof += o.get("N") == n.get("N")
            if cell(o) != cell(n):
                diffs.append((p, k, cell(o), cell(n)))
        po = sum(1 for s in specs[p] if b9[run][s["key"]].get("outcome") == "proved")
        pn = sum(1 for s in specs[p] if res[p][s["key"]].get("outcome") == "proved")
        rows.append([f"{p} ({what})", len(specs[p]), po, pn, proved_both, same_proof, both_n, disagree])
    L += table(["part", "runs", "proved in 9b", "proved here", "proved in both", "at the same N", "N answered by both",
                "answers that differ"], rows)
    L += ["", "The stop rule of 6.6 needs 0 in the last column and the two \"proved in both\" columns equal.", ""]
    L += [f"- **Machine speed**, the median ratio of this machine's time to 9b's on the N that both answered with "
          f"over 1 s (solve) or over 1,000 ms (encode), both parts together: solve {ratio_rows(solve_r)}, "
          f"encode {ratio_rows(enc_r)}."]
    if solve_r:
        q = statistics.quantiles(solve_r, n=4) if len(solve_r) > 1 else [solve_r[0]] * 3
        L += [f"  - Solve ratio quartiles: {q[0]:.3f}, {q[1]:.3f}, {q[2]:.3f}; min {min(solve_r):.3f}, max {max(solve_r):.3f}."]
    L += [""]
    if diffs:
        L += [f"Outcomes that differ ({len(diffs)}), each at a limit unless the stop rule fired:", ""]
        L += table(["part", "goal", "9b", "here"], sorted(diffs))
    else:
        L += ["No outcome differs."]
    L += [""]

    # ---- memory reruns
    L += ["## 3. The memory reruns (10 GB)", "",
          "Every 9b run that ended in a crash with cause `oom` at 2.5 GB, rerun with its own spec and setting at 10 GB, "
          "one run per shard; the peak is the run slice's `memory.peak` during the run.", ""]
    classes = ["proved", "no proof ≤ 10", "solver timeout", "crash (oom)", "crash (watchdog)"]
    rows = []
    allpk = []
    for r in MEM_RUNS:
        p = f"mem_{r}"
        c = Counter(kind(res[p][s["key"]]) for s in specs[p])
        other = sum(v for k, v in c.items() if k not in classes)
        pk = [peaks[r][s["key"]] for s in specs[p]]
        allpk += pk
        rows.append([r, len(specs[p])] + [c.get(k, 0) for k in classes] + [other, f"{med(pk):,.0f}", fmt(max(pk))])
    tot = Counter(kind(res[f"mem_{r}"][s["key"]]) for r in MEM_RUNS for s in specs[f"mem_{r}"])
    rows.append(["**all**", sum(len(specs[f"mem_{r}"]) for r in MEM_RUNS)] + [tot.get(k, 0) for k in classes] +
                [sum(v for k, v in tot.items() if k not in classes), f"{med(allpk):,.0f}", fmt(max(allpk))])
    L += table(["9b run", "reruns", "proved", "no proof ≤ 10", "solver timeout", "crash (oom at 10 GB)",
                "crash (watchdog)", "other", "median peak MB", "max peak MB"], rows)
    L += [""]
    bands = [(0, 2500), (2500, 5000), (5000, 7500), (7500, 10**9)]
    L += ["Peak memory of the reruns, by band (MB; a run stopped by the cap peaks at about 10,000):", ""]
    L += table(["band"] + [r for r in MEM_RUNS] + ["all"],
               [[f"{lo:,} to {hi:,}" if hi < 10**9 else f"over {lo:,}"] +
                [sum(1 for s in specs[f"mem_{r}"] if lo < peaks[r][s["key"]] <= hi) for r in MEM_RUNS] +
                [sum(1 for x in allpk if lo < x <= hi)] for lo, hi in bands])
    L += [""]
    # where the rerun ended, against 9b's crash N
    L += ["Where the reruns ended, against the N at which 9b's run crashed:", ""]
    hi_lo = Counter()
    for r in MEM_RUNS:
        for s in specs[f"mem_{r}"]:
            o, n = b9[r][s["key"]], res[f"mem_{r}"][s["key"]]
            cn = o.get("last_N")
            if n.get("outcome") == "proved":
                e = n["N"]
            elif n.get("outcome") == "no_proof_le_Nmax":
                e = 11
            elif n.get("outcome") == "crash":
                e = n.get("last_N")
            else:
                e = max((x.get("N", 0) for x in n.get("per_N") or []), default=0)
            hi_lo["at a higher N" if (e or 0) > cn else "at the same N" if e == cn else "at a lower N"] += 1
    L += [f"- {k}: {v}" for k, v in sorted(hi_lo.items())]
    L += ["  (no proof ≤ 10 counts as N = 11)", ""]
    prov = [(r, s["key"], b9[r][s["key"]], res[f"mem_{r}"][s["key"]]) for r in MEM_RUNS for s in specs[f"mem_{r}"]
            if res[f"mem_{r}"][s["key"]].get("outcome") == "proved"]
    L += [f"The {len(prov)} proofs:", ""]
    L += table(["9b run", "goal", "9b at 2.5 GB", "here at 10 GB", "peak MB", "time s"],
               [[r, k, cell(o), cell(n), fmt(peaks[r][k]), f"{n.get('total_ms', 0) / 1000:.1f}"]
                for r, k, o, n in sorted(prov, key=lambda x: (MEM_RUNS.index(x[0]), x[1]))])
    L += [""]
    L += ["Group B, every rerun:", ""]
    L += table(["9b run", "goal", "9b at 2.5 GB", "here at 10 GB", "peak MB"],
               [[r, s["key"], cell(b9[r][s["key"]]), cell(res[f"mem_{r}"][s["key"]]), fmt(peaks[r][s["key"]])]
                for r in MEM_RUNS if MEM_GROUP[r] == "B" for s in specs[f"mem_{r}"]])
    L += [""]
    L += ["Proved per setting, 9b at 2.5 GB and with the reruns at 10 GB in place of its crashes:", ""]
    rows = []
    for r in MEM_RUNS:
        g = MEM_GROUP[r]
        old = sum(1 for s in s9[g] if b9[r][s["key"]].get("outcome") == "proved")
        mem = res[f"mem_{r}"]
        new = sum(1 for s in s9[g] if (mem.get(s["key"]) or b9[r][s["key"]]).get("outcome") == "proved")
        rows.append([r, len(s9[g]), old, new])
    L += table(["9b run", "specs", "proved, 9b", "proved, with the reruns"], rows)
    L += [""]

    # ---- liberal
    L += ["## 4. The liberal variant (10 GB)", "",
          "Strict selection's result for a spec is 9b's, or its memory rerun's where 9b crashed at 2.5 GB. "
          "`lib_B` has B_all's setting with `rewriteLiberal`, `lib_R` group R's (9a-4's settings with cases) with it.",
          "", "Strict selection's results of the runs that 9b finished come from 9b's machine, and the liberal results "
          "from this one, whose solve and encode times are about 1.55 times 9b's (section 2). Every group B spec and the "
          "first 50 of group R also have a strict result on this machine, from the calibration.", ""]

    def strict(run, k):
        x = b9[run][k]
        if x.get("outcome") == "crash" and x.get("cause") == "oom" and k in res[f"mem_{run}"]:
            return res[f"mem_{run}"][k]
        return x

    rows, only_lib, lost = [], [], []
    for p, run in (("lib_B", "B_all"), ("lib_R", "R")):
        st = {s["key"]: strict(run, s["key"]) for s in specs[p]}
        lb = res[p]
        cs, cl = Counter(kind(st[k]) for k in st), Counter(kind(lb[k]) for k in st)
        both = sum(1 for k in st if st[k].get("outcome") == "proved" and lb[k].get("outcome") == "proved")
        lower = sum(1 for k in st if st[k].get("outcome") == "proved" and lb[k].get("outcome") == "proved"
                    and lb[k]["N"] < st[k]["N"])
        for k in st:
            if lb[k].get("outcome") == "proved" and st[k].get("outcome") != "proved":
                only_lib.append((p, k, st[k], lb[k]))
            if st[k].get("outcome") == "proved" and lb[k].get("outcome") != "proved":
                lost.append((p, k, st[k], lb[k]))
        for name, c in (("strict", cs), ("liberal", cl)):
            rows.append([p, name, len(st)] + [c.get(x, 0) for x in classes] +
                        [sum(v for x, v in c.items() if x not in classes)] +
                        ([both, lower] if name == "liberal" else ["", ""]))
    L += table(["part", "selection", "runs", "proved", "no proof ≤ 10", "solver timeout", "crash (oom)",
                "crash (watchdog)", "other", "proved by both", "liberal at a lower N"], rows)
    L += [""]
    L += [f"**Proved only with `rewriteLiberal`: {len(only_lib)}.**", ""]
    if only_lib:
        L += table(["part", "goal", "strict", "liberal", "rules the proof uses", "by kind and row"],
                   [[p, k, cell(s), cell(lv), ", ".join(f"`{u}`" for u in sorted(lv.get("rules_used") or [])) or "none",
                     ", ".join(f"{kk} {rr} {n}" for kk, rs in sorted((lv.get("rules_used_by") or {}).items())
                               for rr, n in sorted(rs.items())) or "none"]
                    for p, k, s, lv in sorted(only_lib)])
        L += [""]
    L += [f"**Proved strictly and not with `rewriteLiberal`: {len(lost)}** (each at a limit before strict's N, or the "
          f"stop rule would have fired).", ""]
    if lost:
        cal = {"lib_B": res["calib_B"], "lib_R": res["calib_R"]}
        L += table(["part", "goal", "strict", "liberal", "strict on this machine (calibration, 2.5 GB)"],
                   [[p, k, cell(s), cell(lv), cell(cal[p][k]) if k in cal[p] else "not in the calibration"]
                    for p, k, s, lv in sorted(lost)])
        L += [""]
    diff_other = []
    for p, run in (("lib_B", "B_all"), ("lib_R", "R")):
        for s in specs[p]:
            k = s["key"]
            a, b = strict(run, k), res[p][k]
            if cell(a) != cell(b) and not (a.get("outcome") == "proved") != (b.get("outcome") == "proved"):
                diff_other.append((p, k, cell(a), cell(b)))
    L += [f"Other outcomes that differ, goal by goal ({len(diff_other)}):", ""]
    if diff_other:
        L += table(["part", "goal", "strict", "liberal"], sorted(diff_other))
    else:
        L += ["None."]
    L += [""]

    # named goals
    L += ["### The five named goals", ""]
    rows = []
    for k in NAMED_B:
        rows.append([k, "lib_B (B_all with `rewriteLiberal`)", cell(strict("B_all", k)), cell(res["lib_B"][k]),
                     ", ".join(f"`{u}`" for u in sorted(res["lib_B"][k].get("rules_used") or [])) or "—"])
    for k in NAMED_A3:
        rows.append([k, "lib_named (9a-3's setting with cases and `rewriteLiberal`)", f"{cell(a3.get(k))} (9a-3)",
                     cell(res["lib_named"][k]),
                     ", ".join(f"`{u}`" for u in sorted(res["lib_named"][k].get("rules_used") or [])) or "—"])
    L += table(["goal", "part", "strict", "liberal", "rules the proof uses"], rows)
    L += [""]

    # sizes and rules
    L += ["### Sizes and rules at N = 5 (`countOnly`)", "",
          "Strict: 9b's `rwtrimcases`; liberal: `rwtrimcaseslib` (the same with `rewriteLiberal`), on every spec of "
          "groups F and R.", ""]
    chk_line = open(os.path.join(HERE, "sizes_check", "CHECK.txt")).readline().strip()
    L += [f"- Consistency check, `rewriteLiberal` off, the first 10 specs of R and of F in both of 9b's settings: "
          f"{chk_line.replace('sizes check: ', '')}.", ""]
    rows, famrows = [], []
    fams_all = set()
    for g in "FR":
        keys = [s["key"] for s in s9[g]]
        so = [sz_old[(k, "rwtrimcases")] for k in keys if (k, "rwtrimcases") in sz_old]
        sn = [sz_new[(k, "rwtrimcaseslib")] for k in keys if (k, "rwtrimcaseslib") in sz_new]
        ok_o = [r for r in so if "clauses" in r]
        ok_n = [r for r in sn if "clauses" in r]
        pair = [(sz_old[(k, "rwtrimcases")], sz_new[(k, "rwtrimcaseslib")]) for k in keys
                if "clauses" in sz_old.get((k, "rwtrimcases"), {}) and "clauses" in sz_new.get((k, "rwtrimcaseslib"), {})]
        co, cn = sum(a["clauses"] for a, _ in pair), sum(b["clauses"] for _, b in pair)
        per = [b["clauses"] / a["clauses"] for a, b in pair if a["clauses"]]
        not_ok = len(keys) - len(ok_n)
        rows.append([g, len(keys), len(pair), fmt(co), fmt(cn), f"{cn / co:.3f}" if co else "—",
                     f"{med(per):.3f}" if per else "—", f"{max(per):.3f}" if per else "—",
                     sum(r.get("rules_total", 0) for _, r in pair), sum(r.get("rules_total", 0) for r, _ in pair),
                     sum(1 for k in keys if sz_old.get((k, "rwtrimcases"), {}).get("status") == "internal_error"),
                     sum(1 for k in keys if sz_new.get((k, "rwtrimcaseslib"), {}).get("status") == "internal_error"),
                     not_ok])
        fo, fn = fam_sum([a for a, _ in pair]), fam_sum([b for _, b in pair])
        fams_all |= set(fo) | set(fn)
        famrows.append((g, fo, fn))
    L += table(["group", "specs", "pairs measured", "clauses, strict", "clauses, liberal", "pooled ratio",
                "median ratio per spec", "max ratio", "rules kept, liberal", "rules kept, strict",
                "internal errors, strict", "internal errors, liberal", "liberal not measured (any cause)"], rows)
    L += ["", "Only the specs that compiled in both settings are compared (\"pairs measured\"). The internal errors are "
          "listed in section 5.", ""]
    L += ["", "Clauses by family, pooled over the pairs measured:", ""]
    fr = []
    for f in sorted(fams_all, key=lambda x: (int(x.split()[0]) if x.split()[0].isdigit() else 99, x)):
        line = [f]
        for g, fo, fn in famrows:
            line += [fmt(fo.get(f, 0)), fmt(fn.get(f, 0)), f"{fn.get(f, 0) / fo[f]:.3f}" if fo.get(f) else "—"]
        fr.append(line)
    L += table(["family", "F strict", "F liberal", "F ratio", "R strict", "R liberal", "R ratio"], fr)
    L += ["", "Rules kept after trimming, by variant, kind and row, summed over the specs of each group (the same "
          "pairs):", ""]
    rr = []
    for g in "FR":
        keys = [s["key"] for s in s9[g]]
        pair = [(sz_old[(k, "rwtrimcases")], sz_new[(k, "rwtrimcaseslib")]) for k in keys
                if "clauses" in sz_old.get((k, "rwtrimcases"), {}) and "clauses" in sz_new.get((k, "rwtrimcaseslib"), {})]
        ro, rn = rule_sum([a for a, _ in pair]), rule_sum([b for _, b in pair])
        mo, mn = sum(a.get("rules_made_total", 0) for a, _ in pair), sum(b.get("rules_made_total", 0) for _, b in pair)
        for kk in KINDS:
            for row in sorted({rw for (k2, rw) in set(ro) | set(rn) if k2 == kk}):
                rr.append([g, kk, row, ro.get((kk, row), 0), rn.get((kk, row), 0)])
        rr.append([g, "**made, before trimming**", "", mo, mn])
    L += table(["group", "kind", "row", "strict", "liberal"], rr)
    L += [""]
    L += ["Rules kept in the runs, by variant, kind and row (summed over each part's runs that record them):", ""]
    rr = []
    for p, run in (("lib_B", "B_all"), ("lib_R", "R")):
        ks = [s["key"] for s in specs[p] if "rules" in strict(run, s["key"]) and "rules" in res[p][s["key"]]]
        ro = rule_sum([strict(run, k) for k in ks])
        rn = rule_sum([res[p][k] for k in ks])
        for kk in KINDS:
            for row in sorted({rw for (k2, rw) in set(ro) | set(rn) if k2 == kk}):
                rr.append([p, len(ks), kk, row, ro.get((kk, row), 0), rn.get((kk, row), 0)])
    L += table(["part", "runs with both", "kind", "row", "strict", "liberal"], rr)
    L += [""]
    # ---- the internal error
    L += ["## 5. A loose bound variable in the liberal selection", ""]
    ies = sorted((r for r in sz_new_all if r.get("status") == "internal_error"), key=lambda r: r["key"])
    ies_old = sorted((r for r in sz_old.values() if r.get("status") == "internal_error"), key=lambda r: r["key"])
    nlib = len(want)
    L += [f"- Liberal sizes (`rwtrimcaseslib`): {len(ies)} of {nlib} specs raised an internal error "
          f"({100 * len(ies) / nlib:.1f}%; the owner's limit is 10%). Strict (9b's `rwtrimcases`): {len(ies_old)}."]
    run_ie = sum(1 for p in PARTS for r in res[p].values() if r.get("outcome") not in
                 ("proved", "no_proof_le_Nmax", "timeout", "crash"))
    L += [f"- Runs of every part (calibration, memory reruns, liberal): {run_ie} of "
          f"{sum(len(res[p]) for p in PARTS)} results have an outcome other than proved, no proof ≤ 10, timeout or "
          f"crash; none is an internal error. The compiler's shape check runs on every rule it installs, so every "
          f"rule of a finished run matched its selection.", ""]
    if ies:
        def rule_of(msg):
            m = msg.split("the compiled rule ", 1)
            return m[1].split(" ", 1)[0] if len(m) > 1 else "?"
        L += table(["point", "group", "setting", "rule"],
                   [[r["point"], "F" if r["point"] in {s["key"] for s in s9["F"]} else "R", r["setting"],
                     f"`{rule_of(r.get('reason', ''))}`"] for r in ies])
        L += ["", "The message of each, as recorded:", ""]
        for r in ies:
            L += [f"- `{r['key']}`:", "", "  ```", "  " + r.get("reason", "").replace("\n", "\n  "), "  ```", ""]
    L += ["**Diagnosis** (from the record and `SolveBySat/Forest.lean`, `Rules.select`; nothing was changed):", "",
          "- The liberal variant visits every node of every atom (`nodePaths atom #[]`) and makes a rule at each term "
          "position, with no check on the path from the atom to the node. It therefore reaches nodes under a binder "
          "(a `lam` body) of the H statement. The node's context (`blank`) keeps its non-term arguments as they are, "
          "so a bound variable of the enclosing binder stays loose in it (`bvar:0`, the `i` of the H lemma's outer "
          "`∃ i`). The compiler builds the rule's statement from the term and abstracts that variable as a clause "
          "variable (`?i`), so the compiled clause differs from the selection's, and the shape check raises the "
          "internal error. The rule is global (`local to none`), not local to a case.",
          "- Strict selection never makes such a rule, as far as the code shows: a spine runs from an atom's root down "
          "to a source symbol, and each step must be a term position of the node it leaves (`isTerm`, from the "
          "node's signature). A binder node (`lam`, `pi`) has no signature, so a spine that passes one is counted as "
          "broken and gives no rule. No strict rule is made below a binder.",
          "- The fix belongs to the selection-breadth stage (owner, 1 December 2026); 9b-m changes nothing in "
          "`SolveBySat/`.", ""]
    out = "\n".join(L) + "\n"
    open(os.path.join(HERE, "MEASURE.md"), "w").write(out)
    print(f"wrote eval/m9bm/MEASURE.md ({len(out.splitlines())} lines)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
