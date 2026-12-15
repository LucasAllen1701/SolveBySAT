#!/usr/bin/env python3
"""10d-fix-2 step 4.1 (M10_PLAN 7.6.4, decision 1.1): reproduce finding 3.

usage: python3 eval/m10/fix2/repro.py LABEL [serve [FILE]]   (from the repository's root; writes eval/m10/fix2/repro_LABEL/)

With `serve`, the file (default `eval/m10/fix2/Repro.lean`) is opened as an editor opens it: the language-server probe
`eval/m10/probe/lsp_probe.py --serve` starts `lake serve`, which starts the worker `lean --worker`; strace follows them
all, and the probe waits 240 s after opening the file.

Runs `lake lean eval/m10/fix2/Repro.lean` (the owner's Test1.lean with the call of its line 49) under the 24 GB cap
(`Test/capped.sh`) and `strace -f -tt -e trace=clone,clone3,fork,vfork,execve`, the process-creation calls with
their results (a failing one ends in `= -1 ENOMEM …`). Meanwhile it samples, every 50 ms, the Lean worker's `VmSize`,
`VmRSS`, `VmData` and `VmPeak` (`/proc/<pid>/status`), the system's `CommitLimit` and `Committed_AS` (`/proc/meminfo`)
and the number of `cadical` processes. Then it writes `summary.txt`: the setting, each failing call with the sample
just before it, the peaks, and Lean's messages.

Files: `strace.txt` (filtered to the solver's starts and every failing call: the thread starts are many),
`samples.tsv`, `lean.out`, `summary.txt`.
"""
import datetime
import os
import re
import subprocess
import sys
import time

label = sys.argv[1]
serve = len(sys.argv) > 2 and sys.argv[2] == "serve"
lfile = sys.argv[3] if len(sys.argv) > 3 else "eval/m10/fix2/Repro.lean"
out = f"eval/m10/fix2/repro_{label}"
os.makedirs(out, exist_ok=True)


def meminfo():
    d = {}
    for line in open("/proc/meminfo"):
        k, v = line.split(":", 1)
        d[k] = int(v.split()[0])
    return d


def status(pid):
    d = {}
    try:
        for line in open(f"/proc/{pid}/status"):
            k, v = line.split(":", 1)
            if k in ("VmSize", "VmRSS", "VmData", "VmPeak", "Threads"):
                d[k] = int(v.split()[0])
    except OSError:
        return None
    return d


def procs():
    """The Lean worker's pid (a `lean` whose command line names Repro.lean), and the number of cadical processes."""
    worker, cad = None, 0
    for p in os.listdir("/proc"):
        if not p.isdigit():
            continue
        try:
            comm = open(f"/proc/{p}/comm").read().strip()
            cmd = open(f"/proc/{p}/cmdline", "rb").read().split(b"\0")
        except OSError:
            continue
        if comm == "cadical":
            cad += 1
        if comm == "lean" and any(os.path.basename(lfile).encode() in c for c in cmd):
            worker = int(p)
    return worker, cad


setting = open("/proc/sys/vm/overcommit_memory").read().strip()
mi0 = meminfo()
raw = f"{out}/strace_raw.txt"
run = (["python3", "eval/m10/probe/lsp_probe.py", lfile, "--serve", "--watch-solvers", "--wait", "240"] if serve
       else ["lake", "lean", lfile])
cmd = ["Test/capped.sh", "strace", "-f", "-tt", "-e", "trace=clone,clone3,fork,vfork,execve", "-o", raw] + run
env = dict(os.environ, CAP_MB="24000")
t0 = time.time()
with open(f"{out}/lean.out", "w") as lo:
    proc = subprocess.Popen(cmd, stdout=lo, stderr=subprocess.STDOUT, env=env)
    with open(f"{out}/samples.tsv", "w") as sf:
        sf.write("time\tpid\tVmSize_kB\tVmRSS_kB\tVmData_kB\tVmPeak_kB\tThreads\tCommitLimit_kB\tCommitted_AS_kB"
                 "\tMemAvailable_kB\tcadical\n")
        while proc.poll() is None:
            w, cad = procs()
            st = status(w) if w else None
            mi = meminfo()
            now = datetime.datetime.now().strftime("%H:%M:%S.%f")
            if st:
                sf.write(f"{now}\t{w}\t{st.get('VmSize', 0)}\t{st.get('VmRSS', 0)}\t{st.get('VmData', 0)}\t"
                         f"{st.get('VmPeak', 0)}\t{st.get('Threads', 0)}\t{mi['CommitLimit']}\t{mi['Committed_AS']}\t"
                         f"{mi['MemAvailable']}\t{cad}\n")
                sf.flush()
            time.sleep(0.05)
wall = time.time() - t0

# strace: keep the solver's starts (execve of cadical, and the clone before it) and every failing call
lines = open(raw).read().split("\n")
keep = [l for l in lines if ("= -1 " in l) or ("cadical" in l) or ("execve(" in l) or ("clone" in l and "CLONE_VM" not in l and "CLONE_THREAD" not in l)]
open(f"{out}/strace.txt", "w").write("\n".join(keep) + "\n")
os.remove(raw)

samples = [l.split("\t") for l in open(f"{out}/samples.tsv").read().strip().split("\n")[1:]]


def before(ts):
    best = None
    for s in samples:
        if s[0] <= ts:
            best = s
    return best


fails = [l for l in keep if "= -1 " in l]
peak = {k: max((int(s[i]) for s in samples), default=0) for k, i in (("VmSize", 2), ("VmRSS", 3), ("VmData", 4))}
with open(f"{out}/summary.txt", "w") as f:
    f.write(f"10d-fix-2 step 4.1: finding 3's reproduction, run {label}\n")
    f.write(f"vm.overcommit_memory = {setting}; MemTotal {mi0['MemTotal']} kB, SwapTotal {mi0['SwapTotal']} kB, "
            f"CommitLimit {mi0['CommitLimit']} kB at the start\n")
    f.write(f"command: {' '.join(cmd)} (CAP_MB=24000); wall {wall:.1f} s; exit status {proc.returncode}\n")
    f.write(f"samples: {len(samples)}; peaks of the worker: VmSize {peak['VmSize']} kB, VmRSS {peak['VmRSS']} kB, "
            f"VmData {peak['VmData']} kB\n")
    f.write(f"process-creation calls that failed: {len(fails)}\n")
    for l in fails:
        ts = l.split()[1]
        s = before(ts)
        f.write(f"  {l}\n")
        if s:
            f.write(f"    worker at {s[0]} (pid {s[1]}): VmSize {s[2]} kB, VmRSS {s[3]} kB, VmData {s[4]} kB, "
                    f"threads {s[6]}; CommitLimit {s[7]} kB, Committed_AS {s[8]} kB, MemAvailable {s[9]} kB\n")
    starts = [l for l in keep if "execve(" in l and "cadical" in l]
    f.write(f"solver starts (execve of cadical): {len(starts)}\n")
    for l in starts:
        ts = l.split()[1]
        s = before(ts)
        f.write(f"  {l[:160]}\n")
        if s:
            f.write(f"    worker at {s[0]}: VmSize {s[2]} kB, VmRSS {s[3]} kB, VmData {s[4]} kB\n")
    f.write("Lean's messages:\n")
    for l in open(f"{out}/lean.out"):
        if "solve_by_sat" in l or "error" in l or "resource" in l or "memrun" in l or "solvers under" in l:
            f.write("  " + l)
print(open(f"{out}/summary.txt").read())
