"""10a step 4: drive `lean --server` on one file and timestamp what it publishes.

usage: python3 lsp_probe.py FILE [--edit-after S] [--wait S] [--serve]
Prints, per notification, the time since didOpen (s) and the diagnostics' messages, and $/lean/fileProgress.
With --edit-after S, a didChange at S seconds inserts a comment line at the top of the file (the server cancels
the elaboration of everything after it)."""
import json, subprocess, sys, time, os, threading, argparse

ap = argparse.ArgumentParser()
ap.add_argument("file"); ap.add_argument("--edit-after", type=float); ap.add_argument("--wait", type=float, default=20)
ap.add_argument("--watch-solvers", action="store_true")
ap.add_argument("--serve", action="store_true", help="start `lake serve` (as an editor does) in place of `lake env lean --server`")
a = ap.parse_args()
path = os.path.abspath(a.file)
uri = "file://" + path
text = open(path).read()
p = subprocess.Popen(["lake", "serve"] if a.serve else ["lake", "env", "lean", "--server"], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                     stderr=subprocess.DEVNULL)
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
        if cur != last:
            t = time.monotonic() - t0 if t0 else 0.0
            print(f"{t:7.2f}s solvers under the server: {cur}", flush=True)
            last = cur
        time.sleep(0.1)
if a.watch_solvers: threading.Thread(target=watcher, daemon=True).start()
send({"jsonrpc": "2.0", "id": 0, "method": "initialize", "params": {"processId": os.getpid(), "rootUri": "file://" + os.getcwd(), "capabilities": {}}})
time.sleep(1)
send({"jsonrpc": "2.0", "method": "initialized", "params": {}})
t0 = time.monotonic()
send({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {"uri": uri, "languageId": "lean4", "version": 1, "text": text}}})
if a.edit_after is not None:
    time.sleep(a.edit_after)
    print(f"{time.monotonic()-t0:7.2f}s >>> didChange (insert a comment line at the top)", flush=True)
    send({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {"textDocument": {"uri": uri, "version": 2},
          "contentChanges": [{"range": {"start": {"line": 0, "character": 0}, "end": {"line": 0, "character": 0}}, "text": "-- edit\n"}]}})
    time.sleep(a.wait)
else:
    time.sleep(a.wait)
if a.watch_solvers:
    print(f"{time.monotonic()-t0:7.2f}s at exit, solvers under the server: {sorted(c for (c, n) in descendants(p.pid) if n in ("cadical", "slow_solver.py", "python3"))}", flush=True)
p.kill()
