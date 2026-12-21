#!/usr/bin/env python3
"""10d-fix-3 step 5 (M10_PLAN 7.7): the recorded check of finding 3.

usage: python3 eval/m10/fix3/spawncheck.py
  (once with vm.overcommit_memory = 0, set by the owner: sudo sysctl vm.overcommit_memory=0, and once with 1; system
  settings are changed only by the owner, or with his leave recorded in NOTES.md: M10_PLAN 7.8, follow-up 3)

Runs `.lake/build/bin/m10_spawncheck SIZES MODE` (build it first: lake build m10_spawncheck; its C part, which reserves
the memory, is Test/c/m10_reserve.c, at eval/m10/fix3/reserve.c until 10d-fix-4) for each reservation
(nothing; 20 + 20 GiB and 16 + 16 + 16 GiB, more than this machine's 31.3 GiB of memory and no swap, each mapping
smaller than memory, as in eval/m10/fix2/forktest.py) and each way of starting the solver (`spawn`: posix_spawn, the
tactic's path; `fork`: IO.Process.spawn, as before 10d-fix-3). The executable starts CaDiCaL through runSolverStaged.
Output: eval/m10/fix3/spawncheck_ocN.txt, N the setting.
"""
import subprocess, time, os
oc = open("/proc/sys/vm/overcommit_memory").read().strip()
mem = {l.split(":")[0]: l.split(":")[1].strip() for l in open("/proc/meminfo")}
out = [f"vm.overcommit_memory = {oc} (MemTotal {mem['MemTotal']}, SwapTotal {mem['SwapTotal']}, "
       f"CommitLimit {mem['CommitLimit']}); {time.strftime('%Y-%m-%d %H:%M:%S')}; "
       f"kernel {os.uname().release}"]
for sizes in ["0", "20,20", "16,16,16"]:
    for mode in ["spawn", "fork"]:
        p = subprocess.run([".lake/build/bin/m10_spawncheck", sizes, mode], capture_output=True, text=True, timeout=300)
        out.append(f"$ m10_spawncheck {sizes} {mode}  (exit status {p.returncode})")
        out += ["  " + l for l in p.stdout.rstrip("\n").split("\n")]
        if p.stderr.strip():
            out += ["  stderr: " + l for l in p.stderr.rstrip("\n").split("\n")]
path = f"eval/m10/fix3/spawncheck_oc{oc}.txt"
open(path, "w").write("\n".join(out) + "\n")
print("\n".join(out))
print(f"-> {path}")
