"""10a step 4: drive `lean --server` on one file and timestamp what it publishes.

usage: python3 lsp_probe.py FILE [--edit-after S] [--wait S] [--serve] [--steps JSON] [--sample-out CSV]
Prints, per notification, the time since didOpen (s) and the diagnostics' messages, and $/lean/fileProgress.
With --edit-after S, a didChange at S seconds inserts a comment line at the top of the file (the server cancels
the elaboration of everything after it).

10d-fix (M10_PLAN 7.5) adds:
--steps JSON: a list of steps run in order after didOpen, each {"when": W, "edit": E, "label": "..."}. W is a number
  of seconds after the previous step, or "solver_exit:K" (after the K-th solver process seen under the server has
  exited, counted from the previous step, K from 1; with "+D" appended, D seconds after it), or "line:TEXT" (after a
  diagnostic containing TEXT arrives). A step without "edit" only marks the time. E is {"line": L, "text": T} (line L, from 1, replaced by T; same line count) or {"insert_top": T}.
--sample-out CSV: every 0.5 s, the worker's (`lean --worker`) CPU time (utime + stime from /proc/<pid>/stat, s),
  resident memory (MB) and the number of cadical processes, from didOpen to the end, written to CSV with the times
  of the steps.
--diag-out JSONL: every publishDiagnostics, with its time, version and diagnostics (line from 1, severity, message).
--wait S: seconds to wait after the last step."""
import json, subprocess, sys, time, os, threading, argparse

ap = argparse.ArgumentParser()
ap.add_argument("file"); ap.add_argument("--edit-after", type=float); ap.add_argument("--wait", type=float, default=20)
ap.add_argument("--watch-solvers", action="store_true")
ap.add_argument("--serve", action="store_true", help="start `lake serve` (as an editor does) in place of `lake env lean --server`")
ap.add_argument("--steps"); ap.add_argument("--sample-out")
ap.add_argument("--diag-out", help="write every publishDiagnostics as a JSON line (time, version, diagnostics)")
a = ap.parse_args()
steps = json.loads(a.steps) if a.steps else []
lines_now = None  # the document's lines, kept in step with the edits
diag_texts = []   # every diagnostic message received, for "line:TEXT"
solver_exits = [0]
version = [1]
path = os.path.abspath(a.file)
uri = "file://" + path
text = open(path).read()
p = subprocess.Popen(["lake", "serve"] if a.serve else ["lake", "env", "lean", "--server"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                     stderr=subprocess.DEVNULL, start_new_session=True)
def send(obj):
    b = json.dumps(obj).encode()
    p.stdin.write(b"Content-Length: %d\r\n\r\n" % len(b) + b); p.stdin.flush()
t0 = None
def reader():
    while True:
        hdr = b""
        while not hdr.endswith(b"\r\n\r\n"):
            c = p.stdout.read(1)
            if not c: return
            hdr += c
        n = int([l for l in hdr.decode().split("\r\n") if l.lower().startswith("content-length")][0].split(":")[1])
        msg = json.loads(p.stdout.read(n))
        t = time.monotonic() - t0 if t0 else 0.0
        m = msg.get("method")
        if m == "textDocument/publishDiagnostics":
            ds = msg["params"]["diagnostics"]
            for d in ds: diag_texts.append(d["message"])
            if a.diag_out:
                with open(a.diag_out, "a") as f:
                    f.write(json.dumps({"t": round(t, 3), "version": msg["params"].get("version"), "diagnostics": [
                        {"line": d["range"]["start"]["line"] + 1, "severity": d.get("severity"), "message": d["message"]}
                        for d in ds]}) + "\n")
            print(f"{t:7.2f}s diagnostics v{msg['params'].get('version')}: " +
                  " | ".join(f"L{d['range']['start']['line']+1} {d['message']}" for d in ds), flush=True)
        elif m == "$/lean/fileProgress":
            ps = msg["params"]["processing"]
            print(f"{t:7.2f}s progress: " + ", ".join(f"L{x['range']['start']['line']+1}-{x['range']['end']['line']+1}" for x in ps), flush=True)
threading.Thread(target=reader, daemon=True).start()
def descendants(root):
    kids = {}
    for d in os.listdir("/proc"):
        if not d.isdigit(): continue
        try:
            st = open(f"/proc/{d}/stat").read()
            name = st[st.index("(") + 1:st.rindex(")")]
            ppid = int(st[st.rindex(")") + 2:].split()[1])
        except Exception: continue
        kids.setdefault(ppid, []).append((int(d), name))
    out, todo = [], [root]
    while todo:
        q = todo.pop()
        for (c, n) in kids.get(q, []):
            out.append((c, n)); todo.append(c)
    return out
def watcher():
    last = None
    while True:
        cur = sorted(c for (c, n) in descendants(p.pid) if n in ("cadical", "slow_solver.py", "python3"))
        if last is not None: solver_exits[0] += len(set(last) - set(cur))
        if cur != last:
            t = time.monotonic() - t0 if t0 else 0.0
            print(f"{t:7.2f}s solvers under the server: {cur}", flush=True)
            last = cur
        time.sleep(0.1)
if a.watch_solvers or steps: threading.Thread(target=watcher, daemon=True).start()
def worker_pid():
    for (c, n) in descendants(p.pid):
        try:
            if b"--worker" in open(f"/proc/{c}/cmdline", "rb").read(): return c
        except Exception: pass
    return None
TCK = os.sysconf("SC_CLK_TCK")
samples, marks = [], []
def sampler():
    while True:
        t = time.monotonic() - t0 if t0 else 0.0
        w = worker_pid(); cpu = rss = None
        if w:
            try:
                st = open(f"/proc/{w}/stat").read(); f = st[st.rindex(")") + 2:].split()
                cpu = (int(f[11]) + int(f[12])) / TCK; rss = int(f[21]) * os.sysconf("SC_PAGE_SIZE") / 1e6
            except Exception: pass
        nc = sum(1 for (c, n) in descendants(p.pid) if n == "cadical")
        samples.append((t, cpu, rss, nc))
        time.sleep(0.5)
send({"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {"processId": os.getpid(), "rootUri": "file://" + os.getcwd(), "capabilities": {}}})
time.sleep(1)
send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
t0 = time.monotonic()
send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}}})
if a.sample_out: threading.Thread(target=sampler, daemon=True).start()
def apply_edit(e, label):
    global lines_now
    if lines_now is None: lines_now = text.split("\n")
    version[0] += 1
    if "insert_top" in e:
        lines_now.insert(0, e["insert_top"].rstrip("\n"))
        ch = {"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}}, "text": e["insert_top"]}
    else:
        L = e["line"] - 1
        ch = {"range": {"start": {"line": L, "character": 0}, "end": {"line": L, "character": len(lines_now[L])}}, "text": e["text"]}
        lines_now[L] = e["text"]
    t = time.monotonic() - t0
    marks.append((t, label))
    print(f"{t:7.2f}s >>> didChange v{version[0]}: {label}", flush=True)
    send({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": version[0]},
          "contentChanges": [ch]}})
base_exits = 0
for st in steps:
    w = st["when"]
    if isinstance(w, (int, float)): time.sleep(w)
    elif w.startswith("solver_exit:"):
        k, _, d = w[len("solver_exit:"):].partition("+")
        while solver_exits[0] - base_exits < int(k): time.sleep(0.01)
        if d: time.sleep(float(d))
    elif w.startswith("line:"):
        while not any(w[5:] in m for m in diag_texts): time.sleep(0.01)
    base_exits = solver_exits[0]
    if st.get("edit"): apply_edit(st["edit"], st.get("label", ""))
    else:
        marks.append((time.monotonic() - t0, st.get("label", "")))
        print(f"{marks[-1][0]:7.2f}s >>> {marks[-1][1]}", flush=True)
if steps: time.sleep(a.wait)
elif a.edit_after is not None:
    time.sleep(a.edit_after)
    print(f"{time.monotonic()-t0:7.2f}s >>> didChange (insert a comment line at the top)", flush=True)
    send({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": 2},
          "contentChanges": [{"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}}, "text": "-- edit\n"}]}})
    time.sleep(a.wait)
else:
    time.sleep(a.wait)
if a.watch_solvers:
    print(f"{time.monotonic()-t0:7.2f}s at exit, solvers under the server: {sorted(c for (c, n) in descendants(p.pid) if n in ("cadical", "slow_solver.py", "python3"))}", flush=True)
if a.sample_out:
    with open(a.sample_out, "w") as f:
        f.write("t_s,worker_cpu_s,worker_rss_mb,cadical\n")
        for (t, c, r, n) in samples: f.write(f"{t:.2f},{'' if c is None else f'{c:.2f}'},{'' if r is None else f'{r:.0f}'},{n}\n")
        for (t, l) in marks: f.write(f"# {t:.2f} step: {l}\n")
import signal
try: os.killpg(p.pid, signal.SIGKILL)
except Exception: p.kill()
