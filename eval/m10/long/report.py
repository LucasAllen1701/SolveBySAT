#!/usr/bin/env python3
"""10d-fix-4 step 8 (M10_PLAN 7.8.2): eval/m10/long/LONG.md, from eval/m10/long/manifest.jsonl and results.jsonl alone.

usage: python3 eval/m10/long/report.py      (from the repository's root, or anywhere)

Without the data files it prints where they are and exits 1, writing nothing. The output depends only on the two files,
so it regenerates byte-identically. 7.6.5's W1 to W4 are quoted from eval/m10/fix2/CHAINS.md's table (below, W).
"""
import json, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
MANIFEST = os.path.join(HERE, "manifest.jsonl")
RESULTS = os.path.join(HERE, "results.jsonl")
OUT = os.path.join(HERE, "LONG.md")

# eval/m10/fix2/CHAINS.md (10d-fix-2, M10_PLAN 7.6.5): (goal, lemmas, rewrites by hand, outcome, wall s, memory.peak GB).
# The calls were solve_by_sat [lemmas] (maxNodes := 14) (timeout := 900) over Test1.lean's definitions and lemmas,
# with no tags in scope, each with its `ih` as a hypothesis.
W = {
    "L1": ("W1", "myAddSucc", 4, "proof, N = 9", 138, 1.3),
    "L2": ("W2", "mySuccMul, myAddSucc, myAddAssoc, myAddComm", 8, "time limit at N = 9 (900.29 s)", 901, 2.5),
    "L3": ("W3", "myAddSucc, myMulSucc, myAddAssoc", 5, "time limit at N = 10 (900.29 s)", 901, 2.6),
    "L5": ("W4", "myMulSucc, myDistrib", 4, "proof, N = 9", 186, 1.8),
}


def load(path):
    with open(path, encoding="utf-8") as f:
        return [json.loads(l) for l in f if l.strip()]


def secs(s):
    if s is None:
        return ""
    if s >= 3600:
        return f"{s:.0f} s ({s / 3600:.2f} h)"
    if s >= 60:
        return f"{s:.0f} s ({s / 60:.1f} min)"
    return f"{s:.1f} s"


def gib(mb):
    return f"{mb / 1024:.1f} GiB" if mb is not None else ""


def end_text(r):
    e, n = r["end"], r.get("end_N")
    if e == "proof":
        p = r["proof"]
        return f"proof, N = {p['N']}" + (" (minimal)" if p.get("minimal") else "")
    if e == "time limit":
        return f"time limit at N = {n}"
    if e == "no proof":
        return f"no proof with at most {n} nodes"
    if e == "memory":
        c = r.get("memory_after_clauses")
        return "memory" + (f" (the last solver seen had {c} clauses)" if c else "")
    return e + (f" at N = {n}" if n else "")


def phase_end(P):
    e, n = P.get("end"), P.get("end_N")
    inf = " (inferred from the feedback lines)" if P.get("inferred") else ""
    if e == "proof":
        return f"proof at N = {n}"
    if e == "time limit":
        return f"time limit at N = {n}{inf}"
    if e == "no proof":
        return f"no proof with at most {n} nodes{inf}"
    if e == "error":
        return f"an error at N = {n} while {P.get('stage')}: {P.get('error')}"
    if e == "memory":
        return f"memory, at N = {n}"
    return f"{e}{inf}"


def largest(r):
    best = None
    for P in r.get("phases", []):
        for s in P.get("steps", []):
            c = s.get("clauses_exact") or s.get("clauses_n")
            if c is not None and (best is None or c > best[0]):
                best = (c, f"{s['clauses_exact']:,}" if s.get("clauses_exact") else s.get("clauses"), s["N"], P["phase"])
    return best


def main():
    if not (os.path.exists(MANIFEST) and os.path.exists(RESULTS)):
        print("report.py: the data (eval/m10/long/manifest.jsonl and results.jsonl) is not here: it is on tag m10-data (see eval/README.md), "
              "written by eval/m10/long/make_goals.py and run.py")
        return 1
    man = load(MANIFEST)
    res = load(RESULTS)
    by = {}
    for r in res:
        by.setdefault(r["id"], []).append(r)
    done = [m for m in man if any(r.get("goal_done") for r in by.get(m["id"], []))]
    L = []
    L.append("# Long runs on the owner's goals (10d-fix-4, M10_PLAN 7.8.2)")
    L.append("")
    L.append("Written by `eval/m10/long/report.py` from `manifest.jsonl` and `results.jsonl` (`run.py`); do not edit.")
    L.append("")
    L.append("The goal files (`goals/`, written by `make_goals.py`) are `eval/m10/owner/Test2.lean` (md5 `7ecd968c…`) up to "
             "the goal's theorem, `set_option maxHeartbeats 0`, and the theorem with the call in place of the tactics "
             "named (group C: over Q1's proof of `my_mul_left_cancel`, `eval/m10/fix4/checks.txt`); the owner's tags are "
             "in scope. Each phase is one `lake lean` (compiled) on the milestone 10 machine (Intel Core i5-10400, "
             "31 GiB, no swap), one at a time, under the 24 GB cap (`MemoryMax=24G`, `MemorySwapMax=0`), "
             "`vm.overcommit_memory = 1`. Group L: the search, the call with `(maxNodes := 16) (timeout := 3600)`; the "
             "one shot, `(nodes := k + 2) (timeout := 10800)`, only after a search that stopped at its time limit at "
             "N = k. Group C: C1 to C6 with `(maxNodes := 16) (timeout := 3600)`, C7 to C10 (`solve_by_sat!`) with "
             "`(maxNodes := 16) (timeout := 7200)`, each phase with the full limit.")
    L.append("")
    L.append("Times: the run's wall time is that of `lake lean` on the file (Lean's start and the file's other "
             "declarations included); a phase's time is the summary's total. Per N, the step's time is the summary's; the "
             "solving time is the life of the CaDiCaL process that solved it (seen by polling every 0.1 s, matched to the "
             "step by its input's clause count; a solve under 0.1 s is not seen and shows as 0.0), and the encoding "
             "time is the step's time less the solving time. Counts are as the summary prints "
             "them (three significant digits), or exact (with thousands separators) when the solver's process was seen and its "
             "input's header read. Peak memory: the cap's `memory.peak` (Lean and its solvers).")
    L.append("")
    L.append(f"Goals done: {len(done)} of {len(man)}.")
    L.append("")
    # the summary table
    L.append("## The goals")
    L.append("")
    L.append("| goal | theorem | call | phase | end | time | largest SAT problem | peak memory | proof: pinned call |")
    L.append("| --- | --- | --- | --- | --- | ---: | --- | ---: | --- |")
    for m in man:
        for r in by.get(m["id"], []):
            lg = largest(r)
            lgt = f"{lg[1]} clauses (N = {lg[2]})" if lg else ""
            pc = f"`{r['proof']['pinned']}`" if r.get("proof") and r["proof"].get("pinned") else ""
            L.append(f"| {m['id']} | `{m['theorem']}` | `{m['call']}` | {r['phase']} | {end_text(r)} | "
                     f"{secs(r['wall_s'])} | {lgt} | {gib(r.get('peak_mb'))} | {pc} |")
    L.append("")
    # beside W1 to W4
    L.append("## L1, L2, L3 and L5 beside 7.6.5's W1 to W4")
    L.append("")
    L.append("W1 to W4 (`eval/m10/fix2/CHAINS.md`) were the same `succ` cases, over `Test1.lean`'s definitions with no "
             "tags in scope, each call `solve_by_sat [lemmas] (maxNodes := 14) (timeout := 900)`. Here the owner's "
             "tags of `Test2.lean` are in scope.")
    L.append("")
    L.append("| goal | lemmas | rewrites by hand | 7.6.5: outcome | 7.6.5: wall | 7.6.5: peak | here | outcome | time | largest SAT problem | peak memory |")
    L.append("| --- | --- | ---: | --- | ---: | ---: | --- | --- | ---: | --- | ---: |")
    for lid in ("L1", "L2", "L3", "L5"):
        w = W[lid]
        rs = by.get(lid, [])
        if not rs:
            L.append(f"| {w[0]} / {lid} | {w[1]} | {w[2]} | {w[3]} | {w[4]} s | {w[5]} GB | {lid} | (not run yet) | | | |")
        for i, r in enumerate(rs):
            lg = largest(r)
            lgt = f"{lg[1]} clauses (N = {lg[2]})" if lg else ""
            head = f"| {w[0]} / {lid} | {w[1]} | {w[2]} | {w[3]} | {w[4]} s | {w[5]} GB" if i == 0 else "| | | | | |"
            L.append(f"{head} | {lid} {r['phase']} | {end_text(r)} | {secs(r['wall_s'])} | {lgt} | {gib(r.get('peak_mb'))} |")
    L.append("")
    # per goal
    L.append("## Per goal")
    for m in man:
        rs = by.get(m["id"], [])
        L.append("")
        L.append(f"### {m['id']}: `{m['theorem']}`, {m['replaced_what']}")
        L.append("")
        L.append(f"Lines {m['replaced'][0]} to {m['replaced'][1]} of the theorem (`Test2.lean`"
                 f"{'' if m['group'] == 'L' else ', with Q1’s proof'}) replaced by `{m['call']} {m['options']}`.")
        if not rs:
            L.append("")
            L.append("Not run yet.")
            continue
        for r in rs:
            L.append("")
            L.append(f"**{r['phase']}:** `{r['call_full']}`. End: {end_text(r)}. Wall time {secs(r['wall_s'])}, "
                     f"peak memory {gib(r.get('peak_mb'))}"
                     f"{', OOM kills ' + str(r['oom_kills']) if r.get('oom_kills') else ''}, exit status {r['rc']}.")
            for P in r.get("phases", []):
                L.append("")
                lab = f"Phase {P['phase']} of `solve_by_sat!`" if m["call"].startswith("solve_by_sat!") else "The call"
                extra = []
                if P.get("compiled"):
                    extra.append(P["compiled"])
                if P.get("bound"):
                    extra.append(P["bound"])
                if P.get("tagged"):
                    extra.append(P["tagged"])
                tot = f", total {secs(P['total_s'])}" if P.get("total_s") is not None else ""
                L.append(f"{lab}: {phase_end(P)}{tot}." + (f" ({'; '.join(extra)}.)" if extra else ""))
                if P.get("steps"):
                    L.append("")
                    L.append("| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |")
                    L.append("| ---: | ---: | ---: | ---: | ---: | ---: | --- |")
                    for s in P["steps"]:
                        ans = s.get("answer") or "(none: the phase ended)"
                        if s.get("answer") == "proof":
                            ans = f"proof with {s.get('proof_nodes')} nodes"
                        if s.get("step_s_from") == "feedback":
                            ans += " (from the feedback lines)"
                        v = f"{s['vars_exact']:,}" if s.get("vars_exact") else (s.get("vars") or "")
                        c = f"{s['clauses_exact']:,}" if s.get("clauses_exact") else (s.get("clauses") or "")
                        L.append(f"| {s['N']} | {v} | {c} | "
                                 f"{s['encode_s'] if s.get('encode_s') is not None else ''} | "
                                 f"{s['solve_s'] if s.get('solve_s') is not None else ''} | "
                                 f"{s['step_s'] if s.get('step_s') is not None else ''} | {ans} |")
            if r.get("proof"):
                p = r["proof"]
                L.append("")
                L.append(f"Proof at N = {p['N']}, {'certified minimal' if p.get('minimal') else 'not certified minimal'}"
                         f" (phase {p['phase']}).")
                L.append("")
                L.append(f"- pinned call: `{p.get('pinned')}`")
                if p.get("exact"):
                    L.append(f"- `exact` term: `{p['exact']}`")
                    if "exact_compiles" in r:
                        L.append(f"- pasted in place of the call, the file {'compiles' if r['exact_compiles'] else 'does not compile'}"
                                 f" (`lake lean`, exit status {r['exact_check']['rc']}, {secs(r['exact_check']['wall_s'])})")
                else:
                    L.append("- no `exact` term was offered")
            if r.get("stop"):
                L.append("")
                L.append(f"**Stop rule: {r['stop']}.**")
    text = "\n".join(L) + "\n"
    with open(OUT, "w", encoding="utf-8") as f:
        f.write(text)
    print(f"wrote {OUT} ({len(done)} of {len(man)} goals done)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
