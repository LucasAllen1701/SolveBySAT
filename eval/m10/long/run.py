#!/usr/bin/env python3
"""10d-fix-4 step 7 (M10_PLAN 7.8.2): the long runs on the owner's goals.

usage (from the repository's root):
  python3 eval/m10/long/run.py check        each goal file with `sorry` in place of the call elaborates with no error
                                            (goals_sorry/, written by make_goals.py --sorry); exit 0 when all do
  python3 eval/m10/long/run.py run [--no-push]   the runs, in the order of manifest.jsonl, resuming after the goals done
  python3 eval/m10/long/run.py status       eval/m10/long/STATUS.md from results.jsonl

Run detached: `setsid nohup python3 eval/m10/long/run.py run > eval/m10/long/driver.log 2>&1 &`.

Each phase of a goal is one `lake lean FILE` (compiled), in a systemd user scope in the slice long<pid>.slice, capped at
MemoryMax=24G with MemorySwapMax=0 (as in 10c), one run at a time (the lock eval/.driver.lock), TMPDIR on disk
(eval/m10/long/tmp: the tactic's solver input is a temporary file, removed after each solve; no DIMACS file is kept).
Group L: the search (the call with (maxNodes := 16) (timeout := 3600)), then, only if the search stopped at its time limit
at N = k, the one shot (the call with (nodes := k + 2) (timeout := 10800), file goals/ID_oneshot.lean). Group C: one
run, C1 to C6 with (maxNodes := 16) (timeout := 3600), C7 to C10 (solve_by_sat!) with (timeout := 7200).

Recorded in results.jsonl, one record per goal and phase (see `parse`): per N (and per solve_by_sat! phase), the
variables, the clauses (as the summary prints them, and exactly from the solver's input when its process was seen),
the step's time, its solving time (the life of the CaDiCaL process, seen by polling /proc every 0.1 s and matched to the
step by its input's clause count: a solve shorter than that is recorded as 0.0, with solve_seen false) and the encoding
time (the step's time less the solving time), and the answer. (Under `lake lean` the feedback lines are printed with
the messages after the call, so they give no times.) where the phase ended, its N, the total time,
the slice's peak memory (memory.peak, reset before the run) and its OOM kills; for a proof, its N, whether it is
certified minimal, the pinned call and the `exact` term from "Try this", and whether the file with the `exact` term in
place of the call compiles (`lake lean`, its output kept as out/ID_PHASE_exact.out). Every Lean output is kept in out/
(stdout, and stderr with each line's time since the start).

Stop rules (7.8.2), and only these: a decoder failure, an internal error, an error while solving other than memory.
The driver also stops, as step 7 says, when the disk has less than 15 GB free, or when the runs pass 96 hours.
After each goal, STATUS.md and the goal's data are committed and pushed (unless --no-push).
"""
import fcntl, json, os, re, signal, subprocess, sys, threading, time

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
D = os.environ.get("LONG_DIR", "eval/m10/long")   # LONG_DIR: testing the driver only
MANIFEST = f"{D}/manifest.jsonl"
RESULTS = f"{D}/results.jsonl"
STATUS = f"{D}/STATUS.md"
OUTDIR = f"{D}/out"
CAP = "24G"
MIN_FREE_GB = 15
MAX_HOURS = 96
CG = "/sys/fs/cgroup/user.slice/user-%d.slice/user@%d.service" % (os.getuid(), os.getuid())
STOP_CODE = 20


def die_with_parent():
    import ctypes
    ctypes.CDLL("libc.so.6", use_errno=True).prctl(1, signal.SIGKILL)  # PR_SET_PDEATHSIG


def load(path):
    if not os.path.exists(path):
        return []
    out = []
    with open(path, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if line:
                out.append(json.loads(line))
    return out


def append(path, rec):
    with open(path, "a", encoding="utf-8") as f:
        f.write(json.dumps(rec, ensure_ascii=False) + "\n")


def free_gb():
    st = os.statvfs(ROOT)
    return st.f_bavail * st.f_frsize / 1e9


# ---------------------------------------------------------------------------------------------------------------------
# parsing the tactic's messages

NUM = r"([0-9.]+[kM]?)"
STEP = re.compile(rf"^  N = (\d+): {NUM} variables, {NUM} clauses, ([0-9.]+) s, (.*)$")
STEP_ENC = re.compile(r"^  N = (\d+): stopped by the time limit while encoding, ([0-9.]+) s$")
STEP_EARLY = re.compile(r"^  N = (\d+): no proof \(node bounds\)$")
HEADER = re.compile(r"^(?:.*?: (?:error|info): )?(solve_by_sat(?:! phase (\d+) \(.*?\))?): summary \((.*)\):$")
FEED = re.compile(rf"^solve_by_sat: N = (\d+): {NUM} variables, {NUM} clauses, solving…$")
FEED_PHASE = re.compile(r"^solve_by_sat!: phase (\d+)(.*)$")


def count(s):
    """A count as the summary prints it (fmtCount): 123, 4.5k, 2.7M."""
    if s.endswith("k"):
        return round(float(s[:-1]) * 1e3)
    if s.endswith("M"):
        return round(float(s[:-1]) * 1e6)
    return int(s)


def fmt_count(n):
    """The tactic's fmtCount (SolveBySat/Tactic.lean)."""
    dec = lambda x, d: f"{x // d}.{(x % d) * 10 // d}"
    if n < 1000:
        return str(n)
    if n < 1000000:
        return (dec(n, 1000) if n < 100000 else str(n // 1000)) + "k"
    return (dec(n, 1000000) if n < 100000000 else str(n // 1000000)) + "M"


def answer_of(a):
    if a.startswith("proof with "):
        return "proof", int(a.split()[2])
    if a == "no proof":
        return "no proof", None
    if a == "stopped by the time limit":
        return "time limit", None
    if a.startswith("an error while "):
        return "error", a[len("an error while "):]
    return a, None


def summaries(text):
    """Every summary block in `text`: (who, bang phase or None, mode, [lines])."""
    out, lines = [], text.split("\n")
    i = 0
    while i < len(lines):
        m = HEADER.match(lines[i])
        if m:
            block = []
            j = i + 1
            while j < len(lines) and lines[j].startswith("  "):
                block.append(lines[j])
                j += 1
            out.append((m.group(1), int(m.group(2)) if m.group(2) else None, m.group(3), block))
            i = j
        else:
            i += 1
    return out


def parse_block(block):
    steps, extra = [], {}
    for l in block:
        if m := STEP.match(l):
            a, x = answer_of(m.group(5))
            s = {"N": int(m.group(1)), "vars": m.group(2), "clauses": m.group(3), "clauses_n": count(m.group(3)),
                 "step_s": float(m.group(4)), "answer": a}
            if a == "proof":
                s["proof_nodes"] = x
            if a == "error":
                s["stage"] = x
            steps.append(s)
        elif m := STEP_ENC.match(l):
            steps.append({"N": int(m.group(1)), "vars": None, "clauses": None, "clauses_n": None,
                          "step_s": float(m.group(2)), "answer": "time limit while encoding"})
        elif m := STEP_EARLY.match(l):
            steps.append({"N": int(m.group(1)), "answer": "no proof (node bounds)", "step_s": 0.0})
        elif l.startswith("  compiled in "):
            extra["compiled"] = l.strip()
        elif l.startswith("  N < "):
            extra["bound"] = l.strip()
        elif l.startswith("  node bounds: "):
            extra["bound"] = l.strip()
        elif l.startswith("  the proof is minimal"):
            extra["minimal"] = True
        elif l.startswith("  the proof is not certified minimal"):
            extra["minimal"] = False
        elif l.startswith("  N = ") and "was given" in l:
            extra["minimal"] = False
            extra["given"] = True
        elif l.startswith("  total "):
            extra["total_s"] = float(l.split()[1])
        elif l.startswith("  tagged constants"):
            extra["tagged"] = l.strip()
    return steps, extra


def end_of(msg):
    """Where a phase ended, from its failure message (or None)."""
    if m := re.search(r"solve_by_sat: no proof with at most (\d+) nodes exists in the class", msg):
        return {"end": "no proof", "end_N": int(m.group(1))}
    if m := re.search(r"solve_by_sat: no proof with at most (\d+) nodes; stopped at N = (\d+) after ([0-9.]+) s", msg):
        return {"end": "time limit", "end_N": int(m.group(2)), "no_proof_upto": int(m.group(1))}
    if m := re.search(r"solve_by_sat: stopped at N = (\d+) after ([0-9.]+) s, before the solver answered", msg):
        return {"end": "time limit", "end_N": int(m.group(1))}
    if m := re.search(r"solve_by_sat: an error at N = (\d+) while ([^:]+): (.*)", msg):
        return {"end": "error", "end_N": int(m.group(1)), "stage": m.group(2), "error": m.group(3)}
    return None


def suggestions(out):
    """The "Try this" suggestions: [pinned call, exact term] (each as one string)."""
    lines = out.split("\n")
    for i, l in enumerate(lines):
        if l.rstrip() in ("Try these:", "Try this:") or l.endswith(": Try these:") or l.endswith(": Try this:"):
            sug, cur = [], None
            for l2 in lines[i + 1:]:
                if l2.startswith("  [apply] "):
                    if cur is not None:
                        sug.append(cur)
                    cur = l2[len("  [apply] "):]
                elif cur is not None and l2.startswith("    "):
                    cur += "\n" + l2
                else:
                    break
            if cur is not None:
                sug.append(cur)
            return sug
    return []


# ---------------------------------------------------------------------------------------------------------------------
# running

class Slice:
    def __init__(self):
        self.name = f"long{os.getpid()}.slice"
        self.keeper = subprocess.Popen(["systemd-run", "--user", "--scope", "-q", f"--slice={self.name}",
                                        "sleep", "infinity"], start_new_session=True, preexec_fn=die_with_parent)
        time.sleep(0.5)
        subprocess.run(["systemctl", "--user", "set-property", "--runtime", self.name,
                        f"MemoryMax={CAP}", "MemorySwapMax=0"], check=True)
        self.peak_fd = os.open(os.path.join(CG, self.name, "memory.peak"), os.O_RDWR)

    def reset_peak(self):
        os.write(self.peak_fd, b"reset\n")

    def peak_mb(self):
        return int(os.pread(self.peak_fd, 64, 0)) // (1024 * 1024)

    def oom_kills(self):
        try:
            for l in open(os.path.join(CG, self.name, "memory.events")):
                k, v = l.split()
                if k == "oom_kill":
                    return int(v)
        except OSError:
            return None
        return 0


def watch_solvers(sid, t0, stop, seen):
    """Poll /proc every 0.1 s for `cadical` processes of the session `sid`: seen[pid] = [first, last (s since t0),
    variables, clauses] (the last two from its input's header)."""
    while not stop.is_set():
        now = time.monotonic() - t0
        try:
            for p in os.listdir("/proc"):
                if not p.isdigit():
                    continue
                try:
                    st = open(f"/proc/{p}/stat").read()
                except OSError:
                    continue
                comm = st[st.index("(") + 1:st.rindex(")")]
                if comm != "cadical":
                    continue
                f = st[st.rindex(")") + 2:].split()
                if int(f[3]) != sid:
                    continue
                pid = int(p)
                if pid in seen:
                    seen[pid][1] = now
                else:
                    seen[pid] = [now, now, None, None]
                    try:   # the input file is the last argument; its header `p cnf V C` names the step
                        path = open(f"/proc/{p}/cmdline", "rb").read().split(b"\0")[-2].decode()
                        with open(path) as h:
                            for line in h:
                                if line.startswith("p cnf"):
                                    _, _, v, c = line.split()
                                    seen[pid][2], seen[pid][3] = int(v), int(c)
                                    break
                                if not line.startswith("c"):
                                    break
                    except (OSError, IndexError, ValueError, UnicodeDecodeError):
                        pass
        except OSError:
            pass
        stop.wait(0.1)


def run_lean(sl, path, limit_s, tag):
    """`lake lean path` in the slice; returns (exit code, stdout, [(t, stderr line)], wall s, peak MB, OOM kills,
    solver lives, watchdog)."""
    tmp = os.path.join(ROOT, D, "tmp")
    os.makedirs(tmp, exist_ok=True)
    env = dict(os.environ, TMPDIR=tmp)
    env.pop("SOLVE_BY_SAT_SOLVER", None)
    oom0 = sl.oom_kills()
    sl.reset_peak()
    t0 = time.monotonic()
    p = subprocess.Popen(["systemd-run", "--user", "--scope", "-q", f"--slice={sl.name}",
                          "-p", f"MemoryMax={CAP}", "-p", "MemorySwapMax=0", "lake", "lean", path],
                         cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         start_new_session=True, preexec_fn=die_with_parent)
    out_chunks, err_lines = [], []

    def rd_out():
        for b in iter(lambda: p.stdout.read(65536), b""):
            out_chunks.append(b)

    def rd_err():
        for b in iter(p.stderr.readline, b""):
            err_lines.append((round(time.monotonic() - t0, 3), b.decode("utf-8", "replace").rstrip("\n")))

    th = [threading.Thread(target=rd_out, daemon=True), threading.Thread(target=rd_err, daemon=True)]
    for t in th:
        t.start()
    stop, seen = threading.Event(), {}
    w = threading.Thread(target=watch_solvers, args=(p.pid, t0, stop, seen), daemon=True)
    w.start()
    watchdog = False
    low_disk = False
    while p.poll() is None:
        time.sleep(1)
        el = time.monotonic() - t0
        if el > limit_s and not watchdog:
            watchdog = True
            os.killpg(p.pid, signal.SIGKILL)
        if free_gb() < MIN_FREE_GB and not low_disk:
            low_disk = True
            os.killpg(p.pid, signal.SIGKILL)
    wall = time.monotonic() - t0
    for t in th:
        t.join(10)
    stop.set()
    w.join(5)
    peak = sl.peak_mb()
    oom1 = sl.oom_kills()
    for f in os.listdir(tmp):   # inputs left by a killed solver
        try:
            os.remove(os.path.join(tmp, f))
        except OSError:
            pass
    out = b"".join(out_chunks).decode("utf-8", "replace")
    lives = sorted(seen.values())
    return {"rc": p.returncode, "out": out, "err": err_lines, "wall_s": round(wall, 1), "peak_mb": peak,
            "oom_kills": (oom1 - oom0) if (oom0 is not None and oom1 is not None) else None, "solvers": lives,
            "watchdog": watchdog, "low_disk": low_disk}


def save_output(name, r):
    os.makedirs(os.path.join(ROOT, OUTDIR), exist_ok=True)
    with open(os.path.join(ROOT, OUTDIR, f"{name}.out"), "w", encoding="utf-8") as f:
        f.write(r["out"])
        f.write(f"\n-- exit status {r['rc']}; {r['wall_s']} s; peak {r['peak_mb']} MB\n")
    with open(os.path.join(ROOT, OUTDIR, f"{name}.err"), "w", encoding="utf-8") as f:
        for t, l in r["err"]:
            f.write(f"{t:10.3f}  {l}\n")


def feed_phases(out):
    """The feedback lines (under `lake lean` they are printed with the messages, after the call, so they carry no
    times), split by solve_by_sat! phase: {phase: [(N, vars, clauses)]}."""
    ph, res = 1, {1: []}
    for l in out.split("\n"):
        if m := FEED_PHASE.match(l):
            ph = int(m.group(1))
            res.setdefault(ph, [])
        elif m := FEED.match(l):
            res.setdefault(ph, []).append((int(m.group(1)), m.group(2), m.group(3)))
    return res


def assign_solvers(phases, lives):
    """Each CaDiCaL process seen (in the order they started) is matched to the next step, in the order of the phases and
    their steps, whose clause count (as printed) is its input's: that step gets its solving time (its life, to 0.1 s)
    and its exact counts. A step with no process seen solved in under 0.1 s (solve_seen false, solving time 0.0)."""
    steps = [s for P in phases for s in P["steps"] if s.get("clauses")]
    j = 0
    for first, last, v, c in sorted(lives, key=lambda x: x[0]):
        if c is None:
            continue
        k = j
        while k < len(steps) and steps[k]["clauses"] != fmt_count(c):
            k += 1
        if k == len(steps):
            continue
        st = steps[k]
        st["solve_s"] = round(last - first + 0.1, 1)
        st["solve_seen"] = True
        st["vars_exact"], st["clauses_exact"] = v, c
        j = k + 1
    for P in phases:
        for st in P["steps"]:
            if st.get("clauses") and "solve_s" not in st:
                st["solve_s"], st["solve_seen"] = 0.0, False
            if st.get("step_s") is not None and st.get("solve_s") is not None:
                st["encode_s"] = round(max(0.0, st["step_s"] - st["solve_s"]), 1)


def parse(r, bang, timeout, max_nodes):
    """The record's fields from a run's output."""
    out, err = r["out"], r["err"]
    rec = {"rc": r["rc"], "wall_s": r["wall_s"], "peak_mb": r["peak_mb"], "oom_kills": r["oom_kills"],
           "watchdog": r["watchdog"], "low_disk": r["low_disk"]}
    feeds = feed_phases(out)
    blocks = summaries(out)
    phases = []
    nph = max([1] + list(feeds.keys()) + [b[1] or 1 for b in blocks])
    for ph in range(1, nph + 1):
        blk = [b for b in blocks if (b[1] or 1) == ph]
        fd = feeds.get(ph, [])
        P = {"phase": ph}
        if blk:
            steps, extra = parse_block(blk[-1][3])
            P["mode"] = blk[-1][2]
            P.update(extra)
            P["from"] = "summary"
        else:
            # a phase of solve_by_sat! that failed when a later one found the proof prints no summary: its steps are
            # those of its feedback lines (no step times; the last one's answer unknown), its end inferred (marked)
            steps = [{"N": N, "vars": v, "clauses": c, "clauses_n": count(c), "step_s": None,
                      "answer": "no proof" if i + 1 < len(fd) else None, "from": "feedback"}
                     for i, (N, v, c) in enumerate(fd)]
            P["from"] = "feedback"
        P["steps"] = steps
        phases.append(P)
    assign_solvers(phases, r["solvers"])
    rec["phases"] = phases
    # where each phase ended
    sug = suggestions(out)
    found = re.search(r"solve_by_sat!: the proof was found in phase (\d+)", out)
    proof_phase = int(found.group(1)) if found else (1 if sug and not bang else None)
    if bang:
        parts = re.split(r"\nphase (\d+) \([^)]*\): ", out)
        msgs = {int(parts[i]): parts[i + 1] for i in range(1, len(parts) - 1, 2)}
    else:
        msgs = {1: out}
    for P in phases:
        ph = P["phase"]
        if ph == proof_phase:
            last = [s for s in P["steps"] if s.get("answer") == "proof"]
            P.update({"end": "proof", "end_N": last[-1]["N"] if last else None})
        elif ph in msgs and (e := end_of(msgs[ph])):
            P.update(e)
        elif P["from"] == "feedback" and proof_phase and ph < proof_phase:
            # its time: the run's wall time less the later phases' totals (an upper bound: Lean's start and the file's
            # other declarations are in it)
            dur = r["wall_s"] - sum(Q.get("total_s") or 0 for Q in phases if Q["phase"] > ph)
            P["time_upper_s"] = round(dur, 1)
            lastN = P["steps"][-1]["N"] if P["steps"] else None
            if dur >= timeout - 5 and dur <= timeout + 120:
                P.update({"end": "time limit", "end_N": lastN, "inferred": True})
            elif lastN == max_nodes:
                P.update({"end": "no proof", "end_N": max_nodes, "inferred": True})
                P["steps"][-1]["answer"] = "no proof"
            else:
                P.update({"end": "unknown", "end_N": lastN, "inferred": True})
    # the run as a whole
    oom = bool(r["oom_kills"])
    if proof_phase:
        rec["end"] = "proof"
    elif r["low_disk"]:
        rec["end"] = "low disk"
    elif r["watchdog"]:
        rec["end"] = "watchdog"
    elif oom:
        rec["end"] = "memory"
    elif any(P.get("end") == "error" for P in phases):
        rec["end"] = "error"
    elif phases and all(P.get("end") for P in phases):
        last = phases[-1]["end"]
        rec["end"] = last
        if bang and any(P.get("end") == "time limit" for P in phases) and last != "time limit":
            rec["end"] = "/".join(P["end"] for P in phases)
    else:
        rec["end"] = "crash" if r["rc"] not in (0, 1) else "unknown"
    if rec["end"] == "memory":
        # the N being worked on: the last feedback line's (solving it, or encoding the next)
        # Lean killed: no message at all; the cadical processes seen give the last N solved (its input's size)
        lv = [x for x in r["solvers"] if x[3] is not None]
        rec["memory_after_clauses"] = max(lv, key=lambda x: x[0])[3] if lv else None
        for P in phases:
            if not P.get("end"):
                P.update({"end": "memory", "end_N": None})
    # stop rules (7.8.2): a decoder failure, an internal error, an error while solving other than memory
    stop = None
    if "decoder failed on a satisfiable CNF" in out:
        stop = "a decoder failure"
    elif "solve_by_sat: internal" in out:
        stop = "an internal error"
    elif any(P.get("end") == "error" for P in phases) and not oom:
        stop = "an error while solving (not memory)"
    rec["stop"] = stop
    if proof_phase:
        P = phases[proof_phase - 1]
        rec["proof"] = {"phase": proof_phase, "N": P.get("end_N"), "minimal": P.get("minimal", False),
                        "pinned": sug[0] if sug else None,
                        "exact": sug[1] if len(sug) > 1 else None}
        if not sug:
            rec["proof"]["no_suggestion"] = True
    rec["end_N"] = phases[-1].get("end_N") if phases else None
    return rec


# ---------------------------------------------------------------------------------------------------------------------

def git_push(ids, push):
    if push is None:   # --no-commit (testing the driver)
        return
    paths = [STATUS, RESULTS] + [os.path.join(OUTDIR, f) for f in sorted(os.listdir(os.path.join(ROOT, OUTDIR)))
                                 if any(f.startswith(i + "_") for i in ids)]
    paths += [os.path.join(D, "goals", f) for f in sorted(os.listdir(os.path.join(ROOT, D, "goals")))
              if any(f.startswith(i + "_") for i in ids)]
    subprocess.run(["git", "add", "--"] + paths, cwd=ROOT)
    msg = f"10d-fix-4 step 7: long runs, {', '.join(ids)} done (eval/m10/long/STATUS.md)"
    subprocess.run(["git", "commit", "-q", "-m", msg + "\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
                    "--"] + paths, cwd=ROOT)
    if push:
        for _ in range(3):
            if subprocess.run(["git", "push", "-q", "origin", "m10"], cwd=ROOT).returncode == 0:
                break
            time.sleep(30)


def fmt_h(s):
    return f"{s / 3600:.2f} h" if s >= 3600 else f"{s / 60:.1f} min" if s >= 60 else f"{s:.0f} s"


def write_status(note=""):
    man = load(os.path.join(ROOT, MANIFEST))
    res = load(os.path.join(ROOT, RESULTS))
    total = sum(r["wall_s"] for r in res) + sum(r.get("exact_check", {}).get("wall_s", 0) for r in res)
    lines = ["# Long runs (10d-fix-4, M10_PLAN 7.8.2): status", "",
             f"Updated {time.strftime('%Y-%m-%d %H:%M:%S')}. Goals done: {len({r['id'] for r in res if r.get('goal_done')})}"
             f" of {len(man)}. Time so far: {fmt_h(total)} (the runs and the checks of the `exact` terms). "
             f"Disk free: {free_gb():.0f} GB.", ""]
    if note:
        lines += [note, ""]
    lines += ["| goal | phase | call | end | N | time | peak memory | proof |", "| --- | --- | --- | --- | --- | --- | --- | --- |"]
    for r in res:
        pr = ""
        if r.get("proof"):
            p = r["proof"]
            pr = f"N = {p['N']}{', minimal' if p['minimal'] else ''}"
            if "exact_compiles" in r:
                pr += f"; exact term {'compiles' if r['exact_compiles'] else 'does not compile'}"
        lines.append(f"| {r['id']} | {r['phase']} | `{r['call_full']}` | {r['end']} | {r.get('end_N') or ''} | "
                     f"{fmt_h(r['wall_s'])} | {r['peak_mb'] / 1024:.1f} GiB | {pr} |")
    open(os.path.join(ROOT, STATUS), "w", encoding="utf-8").write("\n".join(lines) + "\n")


def check():
    man = load(os.path.join(ROOT, MANIFEST))
    bad = 0
    for m in man:
        path = f"{D}/goals_sorry/{m['id']}.lean"
        p = subprocess.run(["lake", "lean", path], cwd=ROOT, capture_output=True, text=True)
        out = p.stdout + p.stderr
        errs = [l for l in out.split("\n") if ": error" in l]
        sorries = [l for l in out.split("\n") if "declaration uses `sorry`" in l]
        ok = p.returncode == 0 and not errs
        print(f"{m['id']}: exit {p.returncode}, errors {len(errs)}, sorry warnings {len(sorries)}: {'OK' if ok else 'FAIL'}")
        if not ok:
            bad += 1
            print(out)
    print(f"check: {len(man) - bad} of {len(man)} goal files elaborate with sorry, with no error")
    return 1 if bad else 0


def main():
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    os.chdir(ROOT)
    if cmd == "check":
        sys.exit(check())
    if cmd == "status":
        write_status()
        return
    if cmd != "run":
        sys.exit(__doc__)
    push = None if "--no-commit" in sys.argv else "--no-push" not in sys.argv
    lock = open(os.path.join(ROOT, "eval", ".driver.lock"), "w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        sys.exit("STOP: another eval driver is running")
    man = load(MANIFEST)
    sl = Slice()
    try:
        for m in man:
            done = [r for r in load(RESULTS) if r["id"] == m["id"]]
            if any(r.get("goal_done") for r in done):
                continue
            total = sum(r["wall_s"] for r in load(RESULTS))
            if total > MAX_HOURS * 3600:
                write_status(f"**Stopped: the runs passed {MAX_HOURS} hours.**")
                print("STOP: more than 96 hours", flush=True)
                return STOP_CODE
            if free_gb() < MIN_FREE_GB:
                write_status(f"**Stopped: less than {MIN_FREE_GB} GB free on the disk.**")
                print("STOP: disk", flush=True)
                return STOP_CODE
            bang = m["call"].startswith("solve_by_sat!")
            timeout = int(re.search(r"\(timeout := (\d+)\)", m["options"]).group(1))
            phases = [("search", m["file"], f"{m['call']} {m['options']}", timeout, 16)]
            ran = {r["phase"] for r in done}
            i = 0
            while i < len(phases):
                phase, path, call_full, to, mx = phases[i]
                i += 1
                if phase in ran:
                    rec = [r for r in done if r["phase"] == phase][-1]
                else:
                    nph = 2 if bang else 1
                    print(f"{time.strftime('%H:%M:%S')} {m['id']} {phase}: {call_full}", flush=True)
                    r = run_lean(sl, path, nph * to * 2 + 1800, m["id"])
                    name = f"{m['id']}_{phase}"
                    save_output(name, r)
                    rec = {"id": m["id"], "phase": phase, "file": path, "call_full": call_full,
                           "started": time.strftime("%Y-%m-%d %H:%M:%S")}
                    rec.update(parse(r, bang, to, mx))
                    if rec.get("proof") and rec["proof"].get("exact"):
                        ex = rec["proof"]["exact"]
                        src = open(path, encoding="utf-8").read()
                        # the call's text without a leading `by` (C1, C3, C5: the term `by solve_by_sat …`)
                        tac = call_full[3:] if call_full.startswith("by ") else call_full
                        assert src.count(tac) == 1
                        epath = f"{D}/goals/{m['id']}_{phase}_exact.lean"
                        open(epath, "w", encoding="utf-8").write(src.replace(tac, ex))
                        er = run_lean(sl, epath, 3600, m["id"])
                        save_output(f"{name}_exact", er)
                        rec["exact_compiles"] = er["rc"] == 0 and ": error" not in er["out"]
                        rec["exact_check"] = {"file": epath, "rc": er["rc"], "wall_s": er["wall_s"]}
                    print(f"  -> {rec['end']} N {rec.get('end_N')} {rec['wall_s']} s peak {rec['peak_mb']} MB"
                          f"{' stop: ' + rec['stop'] if rec['stop'] else ''}", flush=True)
                    append(RESULTS, rec)
                    if rec["stop"]:
                        write_status(f"**Stopped by a stop rule of 7.8.2 at {m['id']} ({phase}): {rec['stop']}.**")
                        git_push([m["id"]], push)
                        return STOP_CODE
                    if rec["end"] == "low disk":
                        write_status(f"**Stopped: less than {MIN_FREE_GB} GB free on the disk.**")
                        git_push([m["id"]], push)
                        return STOP_CODE
                # group L's one shot: only after the search stopped at its time limit at N = k
                if m["group"] == "L" and phase == "search" and rec["end"] == "time limit" and rec.get("end_N"):
                    k = rec["end_N"]
                    call1 = f"{m['call']} (nodes := {k + 2}) (timeout := 10800)"
                    p1 = f"{D}/goals/{m['id']}_oneshot.lean"
                    if not os.path.exists(p1):
                        src = open(m["file"], encoding="utf-8").read()
                        assert src.count(call_full) == 1
                        open(p1, "w", encoding="utf-8").write(src.replace(call_full, call1))
                    phases.append(("oneshot", p1, call1, 10800, k + 2))
            # the goal is done
            # rewrite results.jsonl with the mark on the goal's last record (order kept)
            full = load(RESULTS)
            for j in range(len(full) - 1, -1, -1):
                if full[j]["id"] == m["id"]:
                    full[j]["goal_done"] = True
                    break
            with open(RESULTS + ".new", "w", encoding="utf-8") as f:
                for r in full:
                    f.write(json.dumps(r, ensure_ascii=False) + "\n")
            os.replace(RESULTS + ".new", RESULTS)
            write_status()
            git_push([m["id"]], push)
        write_status("**The runs are complete.**")
        git_push([], push)
        print("done", flush=True)
        return 0
    finally:
        try:
            sl.keeper.kill()
        except Exception:
            pass


if __name__ == "__main__":
    sys.exit(main() or 0)
