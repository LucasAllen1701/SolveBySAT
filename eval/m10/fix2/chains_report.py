#!/usr/bin/env python3
"""10d-fix-2 step 9 (M10_PLAN 7.6.5): eval/m10/fix2/CHAINS.md from the runs of `chains_run.py`.

usage: python3 eval/m10/fix2/chains_report.py   (from the repository's root)

Reads `eval/m10/fix2/chains/records.jsonl` (the last record of each goal) and `chains/W<k>.log` (Lean's messages: the
summary, or the error with it), and writes CHAINS.md. Nothing depends on the time it runs: the file regenerates
byte-identically from the same data. Without the data it says where it is and exits 1, writing nothing.
"""
import json
import os
import re
import sys

GOALS = {
    "W1": ("`myAddAssoc`, succ case", "myAddSucc", 4,
           "rw [myAddSucc, myAddSucc, myAddSucc, ih] (the owner's chain; finding 3's call)"),
    "W2": ("`myMulSucc`, succ case", "mySuccMul, myAddSucc, myAddAssoc, myAddComm", 8,
           "mySuccMul twice, myAddSucc twice, ← myAddAssoc, myAddComm y n, myAddAssoc, ih (finding 4's second example)"),
    "W3": ("`myDistrib`, succ case", "myAddSucc, myMulSucc, myAddAssoc", 5,
           "rw [myAddSucc, myMulSucc, myMulSucc, ih, myAddAssoc] (finding 3, 15 December)"),
    "W4": ("`myMulAssoc`, succ case", "myMulSucc, myDistrib", 4,
           "rw [myMulSucc, myMulSucc, myDistrib, ih] (finding 3, 15 December)"),
}

miss = [p for p in ["eval/m10/fix2/chains/records.jsonl"] + [f"eval/m10/fix2/chains/{g}.log" for g in GOALS]
        if not os.path.isfile(p)]
if miss:
    print("eval/m10/fix2/chains_report.py: data missing, CHAINS.md not written "
          "(the data is on tag m10-data; see eval/README.md):", file=sys.stderr)
    for p in miss:
        print(f"  missing: {p}", file=sys.stderr)
    sys.exit(1)

recs = {}
for line in open("eval/m10/fix2/chains/records.jsonl"):
    r = json.loads(line)
    recs[r["goal"]] = r


def feedback(goal):
    """The feedback lines (one per N, written while the call ran), from the log."""
    text = open(f"eval/m10/fix2/chains/{goal}.log").read()
    return re.findall(r"^solve_by_sat: N = (\d+): (\S+) variables, (\S+) clauses, solving…$", text, re.M)


def memrun_peak(goal):
    m = re.search(r"\[memrun\] peak (\d+) MB", open(f"eval/m10/fix2/chains/{goal}.log").read())
    return int(m.group(1)) if m else None


def messages(goal):
    """Lean's messages of the run (its standard output, before the scope's lines), without the file positions."""
    text = open(f"eval/m10/fix2/chains/{goal}.log").read().split("\n--- stderr\n")[0]
    out = []
    for l in text.split("\n"):
        if l.startswith("exit ") or l.startswith("memory.peak ") or re.match(r"solve_by_sat: N = \d+: .*solving…$", l):
            continue
        if "warning: declaration uses `sorry`" in l or "is not explicitly referenced" in l:
            continue
        out.append(re.sub(r"^\S*Chains_W\d\.lean:\d+:\d+: ", "", l))
    return "\n".join(out).strip()


def outcome(msg):
    m = re.search(r"proof with (\d+) nodes\n", msg)
    if "Try this" in msg or "Try these" in msg:
        return f"proof, N = {m.group(1)}" if m else "proof"
    m = re.search(r"no proof with at most (\d+) nodes; stopped at N = (\d+) after ([\d.]+) s", msg)
    if m:
        return f"time limit at N = {m.group(2)} ({m.group(3)} s)"
    m = re.search(r"no proof with at most (\d+) nodes exists in the class", msg)
    if m:
        return f"no proof up to N = {m.group(1)}"
    m = re.search(r"an error at N = (\d+) while ([^:]+):", msg)
    if m:
        return f"error at N = {m.group(1)} ({m.group(2)})"
    return "other (see below)"


out = []
out.append("# Can one call find a chain of four or five rewrites? (10d-fix-2, M10_PLAN 7.6.5)")
out.append("")
out.append("Written by `eval/m10/fix2/chains_report.py` from `eval/m10/fix2/chains/` (`chains_run.py`); do not edit.")
out.append("")
out.append("The goals are in `eval/m10/fix2/Chains.lean`: the definitions and lemmas of the owner's "
           "`eval/m10/owner/Test1.lean`, and group W, the `succ` cases of four of the owner's theorems, each with its "
           "induction hypothesis `ih` as a hypothesis (checked in the file to be the owner's `succ` case, with the same "
           "`ih`). Each call is `solve_by_sat [lemmas] (maxNodes := 14) (timeout := 900)` with the other options at "
           "their defaults, run alone (`lake lean`, compiled) under the 24 GB cap, one at a time, on the milestone 10 "
           "machine (Intel Core i5-10400, 31 GiB). The peak is the cap's `memory.peak`: every process of the run, "
           "Lean and its solvers (pages charged to the scope); the peak RSS is that of the largest process (`Test/memrun.py`), shared file pages included.")
out.append("")
out.append("| goal | theorem | lemmas | rewrites by hand | outcome | wall (s) | memory.peak (GB) | peak RSS (GB) |")
out.append("| --- | --- | --- | ---: | --- | ---: | ---: | ---: |")
for g, (thm, lemmas, k, _) in GOALS.items():
    if g not in recs:
        out.append(f"| {g} | {thm} | {lemmas} | {k} | not run | | | |")
        continue
    r = recs[g]
    peak = f"{r['memory_peak_bytes'] / 1e9:.1f}" if r["memory_peak_bytes"] else ""
    rss = memrun_peak(g)
    rss = f"{rss / 1000:.1f}" if rss else ""
    out.append(f"| {g} | {thm} | {lemmas} | {k} | {outcome(messages(g))} | {r['wall_s']:.0f} | {peak} | {rss} |")
out.append("")
for g, (thm, lemmas, k, chain) in GOALS.items():
    if g not in recs:
        continue
    r = recs[g]
    out.append(f"## {g}: {thm}")
    out.append("")
    out.append(f"By hand: `{chain}`.")
    out.append("")
    out.append("Per N (the feedback lines, as the call wrote them while it ran):")
    out.append("")
    out.append("| N | variables | clauses |")
    out.append("| ---: | ---: | ---: |")
    for n, v, c in feedback(g):
        out.append(f"| {n} | {v} | {c} |")
    out.append("")
    out.append("Lean's messages (the summary):")
    out.append("")
    out.append("```text")
    out.append(messages(g))
    out.append("```")
    out.append("")
open("eval/m10/fix2/CHAINS.md", "w").write("\n".join(out))
print("wrote eval/m10/fix2/CHAINS.md")
