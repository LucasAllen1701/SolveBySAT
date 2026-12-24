"""10e-1 step 6: `Test/run_all.sh`, with its independent sections run at the same time.

usage: setsid nohup python3 Test/run_all_par.py LOG [WORKERS] > /dev/null 2>&1 &   (6 workers by default)

It reads `Test/run_all.sh` itself, so there is no second list of tests: the preamble (up to `status=0`: the build) runs
first; the rest is cut into its top-level sections (each `echo "== …"` with what follows it, and each `for` loop, one
part per item), and every part runs as its own shell with the preamble's settings. A part passes when its shell ends
with status 0 and it left `status` at 0. LOG holds the parts' outputs in `run_all.sh`'s order, so `Test/m10_logcmp.py`
compares it with a record of `Test/m10_runall.sh`, and ends with the same line (exit status, duration, tree). LOG.times
has each part's seconds and exit status.

Not run beside anything else, one after the other once the rest is done: the parts whose result may depend on the
machine's load or on something shared: milestone 10's Lean tests (time limits, cancellation, processes counted), the
README, and the drivers' stop rules (they share `eval/.driver.lock`, and run goals under time limits).
"""
import os
import re
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor

os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
os.environ["PATH"] = os.path.expanduser("~/.elan/bin") + ":" + os.environ["PATH"]
ALONE = re.compile(r"Test/M10|m10_|\$f\b.*M10|README|Encoder\.lean|stop rules?\b|M10\w+")


def parts():
    """The preamble, then the parts of run_all.sh in order."""
    src = open("Test/run_all.sh", encoding="utf-8").read()
    pre, body = src.split("\nstatus=0\n", 1)
    assert body.rstrip("\n").endswith("\nexit $status"), "run_all.sh does not end with `exit $status`"
    lines = body.rstrip("\n").split("\n")[:-1]
    out, cur = [], []
    i = 0
    while i < len(lines):
        l = lines[i]
        if l.startswith("for "):
            j = lines.index("done", i)
            m = re.fullmatch(r"for (\w+) in (.*); do", l)
            assert m, f"unexpected loop: {l}"
            out.append(cur)
            for item in m.group(2).split():
                out.append([f"for {m.group(1)} in {item}; do"] + lines[i + 1:j + 1])
            cur = []
            i = j + 1
            continue
        if l.startswith('echo "== '):
            out.append(cur)
            cur = []
        cur.append(l)
        i += 1
    out.append(cur)
    # comments alone, and nothing else, are no part
    out = [p for p in out if any(x.strip() and not x.startswith("#") for x in p)]
    return pre, ["\n".join(p) for p in out]


def main():
    log = sys.argv[1]
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    git = lambda *a: subprocess.run(["git", *a], capture_output=True, text=True).stdout.strip()
    tree = git("rev-parse", "--short", "HEAD") + (" (dirty)" if git("status", "--porcelain", "-uno") else "")
    t0, d0 = time.time(), time.strftime("%Y-%m-%d %H:%M:%S")
    pre, ps = parts()
    # the settings of the preamble without its build, which has run
    cut = pre.index("if ! lake build")
    settings = pre[:cut].replace('cd "$(dirname "$0")/.."', "").replace("log=$(mktemp)", "")
    b = subprocess.run(["bash", "-c", pre.replace('cd "$(dirname "$0")/.."', "")], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    res = [None] * len(ps)

    def run(i):
        t = time.time()
        r = subprocess.run(["bash", "-c", settings + "\nstatus=0\n" + ps[i] + "\nexit $status"],
                           stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        res[i] = (r.returncode, r.stdout, time.time() - t)

    if b.returncode == 0:
        alone = [i for i, p in enumerate(ps) if ALONE.search("\n".join(x for x in p.split("\n") if not x.startswith("#")))]
        rest = [i for i in range(len(ps)) if i not in alone]
        # the longest first: the reference differentials, then the other differentials and the Lean suites
        weight = lambda i: (0 if "test_m1" in ps[i] or "test_m5" in ps[i] else
                            1 if "diff 600" in ps[i] or "_lean.sh" in ps[i] else 2)
        with ThreadPoolExecutor(workers) as ex:
            list(ex.map(run, sorted(rest, key=weight)))
        for i in alone:
            run(i)
    rc = b.returncode or (1 if any(r[0] for r in res) else 0)
    with open(log, "wb") as f:
        f.write(b.stdout)
        for r in res:
            if r:
                f.write(r[1])
        s = int(time.time() - t0)
        f.write(f"run_all: exit status {rc}; started {d0}, ended {time.strftime('%Y-%m-%d %H:%M:%S')}, {s // 60} min "
                f"({s} s), independent sections in parallel ({workers} workers); tree {tree}\n".encode())
    with open(log + ".times", "w") as f:
        for p, r in zip(ps, res):
            name = next((x for x in p.split("\n") if x.strip() and not x.startswith("#")), "?")
            f.write(f"{r[2]:.0f} s, status {r[0]}: {name}\n" if r else f"not run: {name}\n")
    return rc


if __name__ == "__main__":
    if sys.argv[1:] == ["--list"]:
        for p in parts()[1]:
            q = [x for x in p.split("\n") if not x.startswith("#")]
            print("alone   " if ALONE.search("\n".join(q)) else "parallel", " | ".join(q)[:150])
        sys.exit(0)
    sys.exit(main())
