#!/usr/bin/env python3
"""9a-5 (M9_PLAN 6.7, step 1): the sweep. Compile, without solving, every spec of 9a-3, 9b and 9b-m in every
setting it was run in (eval_run rules9a5), with a given eval_run binary, and compare two sweeps.

  python3 Test/m9a5_sweep.py run EVAL_RUN OUTDIR        one sweep, OUTDIR/results.jsonl (resumable)
  python3 Test/m9a5_sweep.py compare BEFORE AFTER OUT   the comparison, OUT (markdown); exit 1 on a difference

The (spec file, flags) pairs are the settings of the runs and sizes (Test/m9a3_run.py, Test/m9b_run.py,
Test/m9bm_run.py); nodeBounds and exclusivePairs are kept in the flag strings as the runs had them, though they
do not change the compilation. A compile failure is recorded and the sweep goes on.
"""
import json, os, subprocess, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BASE = "nodeBounds,exclusivePairs,rewriteTrim"
A3 = "nodeBounds,exclusivePairs,iffEq,rewrite"
PAIRS = [
    # 9a-3: the runs and the sizes (setting rw)
    ("eval/m9a3/specs.jsonl", A3),
    # 9b: group B in its four settings, F and R; the sizes rwtrim and rwtrimcases on F and R
    ("eval/m9b/specs_B.jsonl", BASE),
    ("eval/m9b/specs_B.jsonl", BASE + ",cases"),
    ("eval/m9b/specs_B.jsonl", BASE + ",iffEq,rewrite"),
    ("eval/m9b/specs_B.jsonl", BASE + ",iffEq,rewrite,cases"),
    ("eval/m9b/specs_F.jsonl", BASE + ",iffEq,rewrite"),
    ("eval/m9b/specs_F.jsonl", BASE + ",iffEq,rewrite,cases"),
    ("eval/m9b/specs_R.jsonl", BASE + ",iffEq,rewrite"),
    ("eval/m9b/specs_R.jsonl", BASE + ",iffEq,rewrite,cases"),
    # 9b-m: lib_B, lib_R (and the liberal sizes on R), the liberal sizes on F, lib_named
    ("eval/m9b/specs_B.jsonl", BASE + ",iffEq,rewrite,cases,rewriteLiberal"),
    ("eval/m9b/specs_R.jsonl", BASE + ",iffEq,rewrite,cases,rewriteLiberal"),
    ("eval/m9b/specs_F.jsonl", BASE + ",iffEq,rewrite,cases,rewriteLiberal"),
    ("eval/m9bm/runs/lib_named/specs_full.jsonl", A3 + ",cases,rewriteLiberal"),
]


def load(p):
    with open(p) as f:
        return [json.loads(l) for l in f if l.strip()]


def run(exe, out):
    os.makedirs(out, exist_ok=True)
    res = os.path.join(out, "results.jsonl")
    for specs, flags in PAIRS:
        p = subprocess.run([exe, "rules9a5", os.path.join(ROOT, specs), res, flags], cwd=ROOT)
        if p.returncode != 0:
            print(f"rules9a5 {specs} {flags}: exit {p.returncode}")
            return p.returncode
    return 0


def rule_id(r):
    return (r["name"], r["kind"], r["row"], r["pos"], tuple(r["ctx"]), r["head"], tuple(r["prems"]),
            tuple(r["vars"]), r["local"])


def compare(before, after, out):
    B = {r["key"]: r for r in load(os.path.join(before, "results.jsonl"))}
    A = {r["key"]: r for r in load(os.path.join(after, "results.jsonl"))}
    lines = ["# 9a-5: the sweep (M9_PLAN 6.7, step 1)", ""]
    keys = sorted(B)
    diffs, failed_before, extra_changed = [], [], []
    by_flags = {}
    for k in keys:
        b, a = B[k], A.get(k)
        st = by_flags.setdefault(b["flags"], {"specs": 0, "ok_before": 0, "ok_after": 0, "rules": 0})
        st["specs"] += 1
        st["ok_before"] += b["status"] == "ok"
        st["ok_after"] += a is not None and a["status"] == "ok"
        if a is None:
            diffs.append((k, "missing after the fix"))
            continue
        if b["status"] != "ok":
            failed_before.append((k, b, a))
            continue
        if a["status"] != "ok":
            diffs.append((k, f"compiled before, {a['status']} after"))
            continue
        st["rules"] += len(b["rules"])
        if [rule_id(r) for r in b["rules"]] != [rule_id(r) for r in a["rules"]]:
            diffs.append((k, "rule sets differ"))
        elif b["dropped"] != a["dropped"] or b["trimmed"] != a["trimmed"]:
            diffs.append((k, "dropped or trimmed rules differ"))
        if b["liberal_extra_total"] != a["liberal_extra_total"]:
            extra_changed.append((k, b["liberal_extra_total"], a["liberal_extra_total"]))
    missing_before = sorted(set(A) - set(B))
    lines += ["| flags | specs | compiled before | compiled after | rules compared |", "|---|---:|---:|---:|---:|"]
    for fl, st in by_flags.items():
        lines.append(f"| `{fl}` | {st['specs']} | {st['ok_before']} | {st['ok_after']} | {st['rules']} |")
    lines += ["", f"Specs compared where compilation succeeded before: "
              f"{sum(1 for k in keys if B[k]['status'] == 'ok')}; differences: {len(diffs)}.", ""]
    for k, why in diffs:
        lines.append(f"- DIFFERENCE `{k}`: {why}")
    for k in missing_before:
        lines.append(f"- DIFFERENCE `{k}`: missing before the fix")
    lines += ["", f"Specs that failed to compile before the fix: {len(failed_before)}.", ""]
    for k, b, a in failed_before:
        lines.append(f"- `{k}`: before {b['status']} ({b['reason'][:200]!r}); after {a['status']}"
                     + (f", {len(a['rules'])} rules" if a["status"] == "ok" else f" ({a['reason'][:200]!r})"))
    lines += ["", "The count of liberal candidates not in the strict selection (`liberal_extra_total`, recorded by "
              f"every run with rewrite) changed for {len(extra_changed)} specs; it is a count, not a rule set.", ""]
    for k, x, y in extra_changed[:50]:
        lines.append(f"- `{k}`: {x} → {y}")
    with open(out, "w") as f:
        f.write("\n".join(lines) + "\n")
    bad = diffs or missing_before or any(a["status"] != "ok" for _, _, a in failed_before)
    print("\n".join(lines))
    return 1 if bad else 0


if __name__ == "__main__":
    if sys.argv[1] == "run":
        sys.exit(run(sys.argv[2], sys.argv[3]))
    if sys.argv[1] == "compare":
        sys.exit(compare(sys.argv[2], sys.argv[3], sys.argv[4]))
    print(__doc__)
    sys.exit(2)
