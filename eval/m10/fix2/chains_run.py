#!/usr/bin/env python3
"""10d-fix-2 step 9 (M10_PLAN 7.6.5): run each goal of group W alone, compiled, under the 24 GB cap, one at a time.

usage: python3 eval/m10/fix2/chains_run.py [W1 W2 W3 W4]   (from the repository's root)

For each goal, a copy of `eval/m10/fix2/Chains.lean` in which the other three calls are replaced by `sorry` is run as
`Test/capped.sh sh -c 'lake lean COPY; cat <the scope's memory.peak>'` with CAP_MB=24000 (`Test/capped.sh`: a systemd
scope with MemoryMax 24000 MB and no swap; `memrun.py` reports the peak RSS of the largest process). The feedback lines
(one per N, on the standard error stream under `lake lean`), the messages (the summary, or the error with it), the
scope's `memory.peak` (every process of the run: Lean and the solvers) and the wall time are kept in
`eval/m10/fix2/chains/W<k>.log`; a record per goal goes to `eval/m10/fix2/chains/records.jsonl`. The copies are removed.
"""
import json
import os
import re
import subprocess
import sys
import time

GOALS = ["W1", "W2", "W3", "W4"]
goals = sys.argv[1:] or GOALS
src = open("eval/m10/fix2/Chains.lean").read()
os.makedirs("eval/m10/fix2/chains", exist_ok=True)
CALL = re.compile(r"(theorem (W\d) .*?:= by\n)(  solve_by_sat [^\n]*)\n", re.S)

for g in goals:
    def keep(m):
        return m.group(0) if m.group(2) == g else m.group(1) + "  sorry\n"
    text = CALL.sub(keep, src)
    assert len(re.findall(r"^  solve_by_sat \[", text, re.M)) == 1, g
    copy = f"eval/m10/fix2/Chains_{g}.lean"
    open(copy, "w").write(text)
    peakcmd = 'cat "/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/memory.peak"'
    cmd = ["Test/capped.sh", "sh", "-c", f"lake lean {copy}; echo \"exit $?\"; echo \"memory.peak $({peakcmd})\""]
    t0 = time.time()
    r = subprocess.run(cmd, capture_output=True, text=True, env=dict(os.environ, CAP_MB="24000"))
    wall = time.time() - t0
    os.remove(copy)
    log = r.stdout + "\n--- stderr\n" + r.stderr
    open(f"eval/m10/fix2/chains/{g}.log", "w").write(log)
    peak = re.search(r"memory\.peak (\d+)", r.stdout)
    rss = re.search(r"\[memrun\] peak (\d+) MB", r.stderr)
    # under `lake lean` the feedback lines are on the standard output, with the messages (fixed after the run: the
    # first version read the standard error only, so its records have no feedback; chains_report.py reads the logs)
    lines = re.findall(r"solve_by_sat: N = (\d+): (\S+) variables, (\S+) clauses, solving…", r.stdout + r.stderr)
    rec = {"goal": g, "wall_s": round(wall, 1), "lean_exit": int(re.search(r"exit (\d+)", r.stdout).group(1)),
           "memory_peak_bytes": int(peak.group(1)) if peak else None, "memrun_peak_rss_mb": int(rss.group(1)) if rss else None,
           "feedback": [{"N": int(n), "variables": v, "clauses": c} for n, v, c in lines]}
    with open("eval/m10/fix2/chains/records.jsonl", "a") as f:
        f.write(json.dumps(rec) + "\n")
    print(json.dumps(rec), flush=True)
