#!/usr/bin/env python3
"""10d-fix-2 step 4.1: Linux's rule for `fork` under vm.overcommit_memory = 0, measured.

usage: sudo sysctl vm.overcommit_memory=0; python3 eval/m10/fix2/forktest.py; sudo sysctl vm.overcommit_memory=1

Reserves private anonymous mappings (never touched: no memory is used), then starts /bin/true with `os.fork()` and
`execv`, as Lean 4.36's `IO.Process.spawn` does (fork, then exec). Output: eval/m10/fix2/forktest.txt.
"""
import mmap, os
GB = 1 << 30
def trial(sizes):
    maps = [mmap.mmap(-1, s * GB, flags=mmap.MAP_PRIVATE | mmap.MAP_ANONYMOUS) for s in sizes]
    data = [l for l in open(f"/proc/{os.getpid()}/status") if l.startswith(("VmSize", "VmData"))]
    try:
        pid = os.fork()
        if pid == 0: os.execv("/bin/true", ["true"])
        res = f"fork ok (status {os.waitpid(pid, 0)[1]})"
    except OSError as e:
        res = f"fork FAILED: {e}"
    for m in maps: m.close()
    return f"mappings {sizes} GiB: {' '.join(x.split()[0]+x.split()[1] for x in data)} kB -> {res}"
for sizes in ([20], [30], [20, 20], [16, 16, 16], [31]):
    try: print(trial(sizes), flush=True)
    except OSError as e: print(f"mappings {sizes} GiB: mmap FAILED: {e}", flush=True)
