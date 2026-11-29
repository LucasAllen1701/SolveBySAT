#!/usr/bin/env python3
"""Milestone 9b (M9_PLAN 5.4): the evaluation's runs, sizes, projection and status.

  python3 Test/m9b_run.py runs pilot|full [--publish]   the N loop (Test/eval_driver.py), one run directory per
                                                        (group, setting), eval/m9b/runs/<name>/
  python3 Test/m9b_run.py sizes pilot|full [--publish]  countOnly sizes per family at N = 5 for groups R and F, with
                                                        and without cases (eval_run sizes9a, settings rwtrim and
                                                        rwtrimcases), into eval/m9b/sizes_N5/
  python3 Test/m9b_run.py project                       eval/m9b/pilot/PROJECTION.md from the pilot's times
  python3 Test/m9b_run.py status                        eval/m9b/STATUS.md

The settings (5.4), with milestone 7's limits, node bounds and exclusive pairs on, `rewriteTrim` at its default (on;
it acts only with `rewrite`), N from 1 to 10:
  B_off    group B, every milestone 9 option off           nodeBounds,exclusivePairs,rewriteTrim
  B_cases  group B, cases                                  ... ,cases
  B_rw     group B, iffEq and rewrite                      ... ,iffEq,rewrite
  B_all    group B, cases, iffEq and rewrite               ... ,iffEq,rewrite,cases
  F        group F, cases, iffEq and rewrite
  R        group R, 9a-4's settings with cases
The stop rules of 5.4 are on in every run (SOLVE_BY_SAT_EVAL_M9B=eval/m9b/expect.jsonl, exit 12); a decoder failure
also stops the shard (exit 3). The pilot is the first 5 specs of each group (group B in each of its four settings); the
full run resumes past it. Resumable: run the same command again.
"""
import json, os, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "Test"))
from m9a2_run import capped_loop, load  # noqa: E402

EXE = os.path.join(ROOT, ".lake/build/bin/eval_run")
OUT = os.path.join(ROOT, "eval", "m9b")
BASE = "nodeBounds,exclusivePairs,rewriteTrim"
RUNS = [("B_off", "B", BASE), ("B_cases", "B", BASE + ",cases"), ("B_rw", "B", BASE + ",iffEq,rewrite"),
        ("B_all", "B", BASE + ",iffEq,rewrite,cases"), ("F", "F", BASE + ",iffEq,rewrite,cases"),
        ("R", "R", BASE + ",iffEq,rewrite,cases")]
PILOT = 5
CHUNK = 20


def specs(group, which):
    sp = load(os.path.join(OUT, f"specs_{group}.jsonl"))
    return sp if which == "full" else sp[:PILOT]


def runs(which, pub):
    rc_all = 0
    for name, group, flags in RUNS:
        sp = specs(group, which)
        d = os.path.join(OUT, "runs", name)
        os.makedirs(d, exist_ok=True)
        path = os.path.join(d, f"specs_{which}.jsonl")
        with open(path, "w") as f:
            for s in sp:
                f.write(json.dumps(s, sort_keys=True) + "\n")
        env = dict(os.environ, SOLVE_BY_SAT_EVAL_FLAGS=flags, SOLVE_BY_SAT_EVAL_M9B=os.path.join(OUT, "expect.jsonl"))
        for v in ("SOLVE_BY_SAT_EVAL_COMPARE", "SOLVE_BY_SAT_EVAL_M9A3", "SOLVE_BY_SAT_EVAL_M9A4"):
            env.pop(v, None)
        hook = [] if not pub else ["--after-shard", f"python3 {os.path.join(ROOT, 'Test/m9b_run.py')} publish 'eval/m9b: runs {name}'"]
        p = subprocess.run(["python3", os.path.join(ROOT, "Test/eval_driver.py"), "run", path, d] + hook, cwd=ROOT, env=env)
        if pub:
            publish(f"eval/m9b: runs {which} {name}, {len(load(os.path.join(d, 'results.jsonl')))} results" +
                    (f" (exit {p.returncode})" if p.returncode else ""))
        if p.returncode:
            print(f"m9b runs: {name} exited {p.returncode}; stopping", flush=True)
            return p.returncode
    return rc_all


def sizes(which, pub):
    out = os.path.join(OUT, "sizes_N5")
    os.makedirs(os.path.join(out, "chunks"), exist_ok=True)
    results, started = os.path.join(out, "results.jsonl"), os.path.join(out, "started.jsonl")
    for p in (results, started):
        open(p, "a").close()
    lines = specs("F", which) + specs("R", which)
    t0 = time.time()
    rc = 0
    for i in range(0, len(lines), CHUNK):
        part = lines[i:i + CHUNK]
        want = [f"{s['key']}|{st}" for s in part for st in ("rwtrim", "rwtrimcases")]
        if all(w in {r["key"] for r in load(results)} for w in want):
            continue
        cs = os.path.join(out, "chunks", f"{which}_{i // CHUNK:03d}.jsonl")
        with open(cs, "w") as f:
            for s in part:
                f.write(json.dumps(s, sort_keys=True) + "\n")
        rc, _ = capped_loop([EXE, "sizes9a", cs, results, started, "5", "rwtrim,rwtrimcases"], results, started, want,
                            f"sizes chunk {which} {i // CHUNK}")
        if pub:
            publish(f"eval/m9b: sizes, {len(load(results))} records")
        if rc:
            break
    tp = os.path.join(out, f"timing_{which}.json")
    old = json.load(open(tp)) if os.path.exists(tp) else {"wall_s": 0.0}
    json.dump({"wall_s": round(old["wall_s"] + time.time() - t0, 1), "specs": len(lines)}, open(tp, "w"))
    return rc


def project():
    lines = ["# 9b pilot: projection of the full run (M9_PLAN 5.4)", ""]
    lines.append("| run | pilot runs | mean s per run (a crash counted as the 300 s watchdog) | runs in the full run | projected h |")
    lines.append("| --- | --- | --- | --- | --- |")
    tot = 0.0
    for name, group, _ in RUNS:
        res = {r["key"]: r for r in load(os.path.join(OUT, "runs", name, "results.jsonl"))}
        pil = specs(group, "pilot")
        ts = [res[s["key"]]["total_ms"] / 1000 if "total_ms" in res[s["key"]] else 300.0 for s in pil]
        m = sum(ts) / len(ts)
        n = len(specs(group, "full"))
        h = m * n / 3600
        tot += h
        lines.append(f"| {name} | {len(ts)} | {m:.1f} | {n} | {h:.2f} |")
    tp = os.path.join(OUT, "sizes_N5", "timing_pilot.json")
    st = json.load(open(tp)) if os.path.exists(tp) else {"wall_s": 0.0, "specs": 1}
    per = st["wall_s"] / max(st["specs"], 1)
    nsz = len(specs("F", "full")) + len(specs("R", "full"))
    sh = per * nsz / 3600
    lines += ["", f"- Runs: {tot:.2f} h projected (the driver adds a few seconds per shard).",
              f"- Sizes (N = 5, with and without cases): {st['wall_s']:.0f} s for the pilot's {st['specs']} specs, "
              f"{per:.1f} s per spec, {nsz} specs: {sh:.2f} h projected.",
              f"- **Total: {tot + sh:.1f} h** (the bound of 5.4 is about 24 h)."]
    os.makedirs(os.path.join(OUT, "pilot"), exist_ok=True)
    open(os.path.join(OUT, "pilot", "PROJECTION.md"), "w").write("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 0


def status():
    lines = ["# eval/m9b: status of the evaluation (M9_PLAN 5.4)", "", f"Updated {time.strftime('%Y-%m-%d %H:%M:%S')}.", ""]
    for name, group, _ in RUNS:
        rs = load(os.path.join(OUT, "runs", name, "results.jsonl"))
        n = len(specs(group, "full"))
        c = {}
        for r in rs:
            c[r.get("outcome")] = c.get(r.get("outcome"), 0) + 1
        lines.append(f"- {name}: {len(rs)} of {n} results" + (": " + ", ".join(f"{k} {v}" for k, v in sorted(c.items())) if c else ""))
        stops = [d for d in load(os.path.join(OUT, "runs", name, "driver.jsonl")) if "stop" in d]
        if stops:
            lines.append(f"  - stops: " + "; ".join(f"{d.get('key')}: {d.get('reason', d['stop'])}" for d in stops))
    ss = load(os.path.join(OUT, "sizes_N5", "results.jsonl"))
    if ss:
        cc = {}
        for r in ss:
            cc[r.get("status")] = cc.get(r.get("status"), 0) + 1
        lines.append(f"- sizes N5: {len(ss)} records: " + ", ".join(f"{k} {v}" for k, v in sorted(cc.items())))
    open(os.path.join(OUT, "STATUS.md"), "w").write("\n".join(lines) + "\n")


def publish(msg):
    """Commit eval/m9b (only) and push m9; a busy index is retried, and a failure is reported, never fatal."""
    status()
    for _ in range(10):
        a = subprocess.run(["git", "add", "eval/m9b"], cwd=ROOT, capture_output=True, text=True)
        if a.returncode == 0:
            if subprocess.run(["git", "diff", "--cached", "--quiet", "--", "eval/m9b"], cwd=ROOT).returncode == 0:
                return
            c = subprocess.run(["git", "commit", "-q", "-m", msg + "\n\nCo-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>",
                                "--", "eval/m9b"], cwd=ROOT, capture_output=True, text=True)
            if c.returncode == 0:
                subprocess.run(["git", "push", "-q", "origin", "m9"], cwd=ROOT, capture_output=True)
                return
        time.sleep(30)
    print(f"publish failed: {msg}", flush=True)


def main(a):
    pub = "--publish" in a
    a = [x for x in a if x != "--publish"]
    if a[:1] == ["runs"] and a[1:] in (["pilot"], ["full"]):
        return runs(a[1], pub)
    if a[:1] == ["sizes"] and a[1:] in (["pilot"], ["full"]):
        return sizes(a[1], pub)
    if a == ["project"]:
        return project()
    if a == ["status"]:
        status(); return 0
    if a[:1] == ["publish"] and len(a) == 2:
        publish(a[1]); return 0
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
