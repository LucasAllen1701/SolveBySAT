#!/usr/bin/env python3
"""Milestone 9a-4 (M9_PLAN 6.3): eval/m9a4/TRIM.md from the data files alone.

  python3 eval/m9a4/report.py

Reads eval/m9a4/sizes_N5/results.jsonl (the countOnly sizes at N = 5, rewriteTrim off and on), eval/m9a3/sizes_N5/
results.jsonl and eval/m9a3/specs.jsonl (9a-3's sizes and groups), eval/m9a4/decision.json (the decision rule),
eval/m9a4/tests/*.txt (the outputs of the tests), and, if the rerun was made, eval/m9a4/runs/results.jsonl with
eval/m9a3/runs/results.jsonl. Without the data it prints what is missing and exits 1, writing nothing.
"""
import json, os, sys
from collections import Counter, defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
A3 = os.path.join(ROOT, "eval", "m9a3")
SIZES = os.path.join(HERE, "sizes_N5", "results.jsonl")
DEC = os.path.join(HERE, "decision.json")
TESTS = os.path.join(HERE, "tests")
NEED = [SIZES, DEC, os.path.join(A3, "sizes_N5", "results.jsonl"), os.path.join(A3, "specs.jsonl"), TESTS]
GROUPS = [("g1_rewrite_B", "1: 8a's rewriting goals, Tier B"), ("g1_rewrite_A", "1: 8a's rewriting goals, Tier A"),
          ("g1_control", "1: 8a's controls"), ("rewrite_B", "2: fresh rewriting goals, Tier B"),
          ("rewrite_A", "2: fresh rewriting goals, Tier A"), ("control", "3: fresh controls")]
REWRITING = {"g1_rewrite_B", "g1_rewrite_A", "rewrite_B", "rewrite_A"}
KINDS = ["subst", "congr", "refl", "symm", "trans"]
ROWS = ["ground", "root", "H"]


def load(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def fmt(n):
    return f"{n:,}"


def main():
    missing = [p for p in NEED if not os.path.exists(p)]
    if missing:
        print("report: missing data: " + ", ".join(os.path.relpath(p, ROOT) for p in missing))
        return 1
    specs = load(os.path.join(A3, "specs.jsonl"))
    group = {s["key"]: s["group"] for s in specs}
    old = {r["point"]: r for r in load(os.path.join(A3, "sizes_N5", "results.jsonl"))}
    new = {(r["point"], r["setting"]): r for r in load(SIZES)}
    if any((k, st) not in new for k in group for st in ("rw", "rwtrim")):
        print("report: eval/m9a4/sizes_N5 is incomplete"); return 1
    dec = json.load(open(DEC))
    out = []
    w = out.append
    w("# 9a-4: trimming that keeps every proof (M9_PLAN 6.3)")
    w("")
    w("Written by `eval/m9a4/report.py` from the data files of `eval/m9a4/` and `eval/m9a3/`. The argument, the "
      "definitions and the cases left out are in NOTES.md (\"9a-4: trimming that keeps every proof\").")
    w("")
    # --- the argument
    w("## 1. The argument")
    w("")
    w("A generated rule is left out only when a kept clause duplicates it (equal up to a renaming of variables and "
      "the order of premises) or covers it (it is an instance under one substitution σ, up to the order of premises). "
      "Seven conditions are checked, among them: σ sends each variable to a variable of the rule's frame or to a "
      "ground term that occurs in a kept atom; the types agree; and no premise has binders or local clauses. Under "
      "them, every proof that uses the rule becomes a proof with the same nodes that uses the covering clause. The "
      "argument was written in NOTES.md, checked against SPEC 6.3 to 6.10, before building. Cases where it gives no "
      "proof are left out of the trimming: a compound non-ground value of σ, premises with binders or local clauses, "
      "data positions, types that cannot be checked, and ground values that occur only in rules.")
    w("")
    skipped = Counter()
    for k in group:
        for a, b, e in new[(k, "rwtrim")].get("trim_skipped", []):
            skipped[e] += 1
    w("Shape matches (condition 1) that were kept, by the first condition that fails, over the 400 specs:")
    w("")
    w("| condition | matches |")
    w("| --- | ---: |")
    for e, n in sorted(skipped.items()):
        w(f"| {e} | {n} |")
    if not skipped:
        w("| (none) | 0 |")
    w("")
    # --- the tests
    w("## 2. The tests")
    w("")
    w("Each line is the summary line of a test's output (`eval/m9a4/tests/`).")
    w("")
    for name in sorted(os.listdir(TESTS)):
        if not name.endswith(".txt"):
            continue
        lines = [l.rstrip("\n") for l in open(os.path.join(TESTS, name)) if l.strip()]
        keep = [l for l in lines if l.startswith(("PASS", "FAIL")) or "comparisons" in l or "calls" in l]
        w(f"- `{name[:-4]}`:")
        for l in keep:
            w(f"  - {l}")
    w("")
    # --- the measurement
    w("## 3. The measurement (countOnly, N = 5)")
    w("")
    bad = [k for k in group if {f: v for f, v in old[k].items() if f not in ("encode_ms", "forest_ms", "hwm_mb")} !=
           {f: v for f, v in new[(k, "rw")].items() if f not in ("encode_ms", "forest_ms", "hwm_mb")}]
    w(f"With `rewriteTrim` off, {len(group) - len(bad)} of {len(group)} specs give 9a-3's `sizes_N5` record in every "
      "field but times and memory.")
    w("")
    w("| group | specs | rules made | left out: duplicate | covered | kept | clauses, 9a-3 | clauses, trimmed | ratio |")
    w("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    tot = Counter()
    for g, label in GROUPS + [("rewriting", "the 300 rewriting specs"), ("all", "all 400")]:
        ks = [k for k in group if (group[k] == g or (g == "rewriting" and group[k] in REWRITING) or g == "all")]
        made = sum(old[k].get("rules_total", 0) for k in ks)
        dup = cov = 0
        for k in ks:
            for _, r, _ in new[(k, "rwtrim")].get("rules_removed_list", []):
                dup += r == "duplicate"
                cov += r == "covered"
        kept = sum(new[(k, "rwtrim")].get("rules_total", 0) for k in ks)
        c0 = sum(old[k]["clauses"] for k in ks)
        c1 = sum(new[(k, "rwtrim")]["clauses"] for k in ks)
        w(f"| {label} | {len(ks)} | {fmt(made)} | {fmt(dup)} | {fmt(cov)} | {fmt(kept)} | {fmt(c0)} | {fmt(c1)} | "
          f"{c1 / c0:.4f} |")
    w("")
    w("**The rules left out**, by reason, kind and row (the row of the rule left out), over the 400 specs:")
    w("")
    w("| reason | kind | " + " | ".join(ROWS) + " | total |")
    w("| --- | --- | " + " | ".join("---:" for _ in ROWS) + " | ---: |")
    for reason in ("duplicate", "covered"):
        for kind in KINDS:
            cells = [sum(new[(k, "rwtrim")].get("rules_removed", {}).get(reason, {}).get(kind, {}).get(r, 0)
                         for k in group) for r in ROWS]
            if sum(cells):
                w(f"| {reason} | {kind} | " + " | ".join(str(c) for c in cells) + f" | {sum(cells)} |")
    w("")
    by = Counter()
    pairs = Counter()
    for k in group:
        for name, reason, cov in new[(k, "rwtrim")].get("rules_removed_list", []):
            src = "a generated rule" if cov.startswith("rw.") else "a clause of H or a local hypothesis"
            by[(reason, src)] += 1
            short = lambda n: n.split("@")[0] + "@" + n.split("@")[1].split("#")[0] if n.startswith("rw.") and "@" in n else n
            pairs[(short(name), reason, short(cov))] += 1
    w("**The covering clause**:")
    w("")
    w("| reason | covered by | rules |")
    w("| --- | --- | ---: |")
    for (reason, src), n in sorted(by.items()):
        w(f"| {reason} | {src} | {n} |")
    w("")
    w("**The most frequent pairs** (rule left out, reason, covering clause; rule names without their index):")
    w("")
    w("| rule left out | reason | covered by | times |")
    w("| --- | --- | --- | ---: |")
    for (a, r, b), n in sorted(pairs.items(), key=lambda x: (-x[1], x[0]))[:15]:
        w(f"| `{a}` | {r} | `{b}` | {n} |")
    w("")
    fams = sorted({f for k in group for st in ("rw", "rwtrim") for f in new[(k, st)].get("families", {})})
    w("**Clauses per family**, pooled over the 300 rewriting specs (N = 5):")
    w("")
    w("| family | 9a-3 (rewriteTrim off) | rewriteTrim on | ratio |")
    w("| --- | ---: | ---: | ---: |")
    rk = [k for k in group if group[k] in REWRITING]
    for f in fams:
        a = sum(new[(k, "rw")].get("families", {}).get(f, 0) for k in rk)
        b = sum(new[(k, "rwtrim")].get("families", {}).get(f, 0) for k in rk)
        w(f"| {f} | {fmt(a)} | {fmt(b)} | {(b / a if a else 1):.4f} |")
    a = sum(new[(k, "rw")]["clauses"] for k in rk)
    b = sum(new[(k, "rwtrim")]["clauses"] for k in rk)
    w(f"| all | {fmt(a)} | {fmt(b)} | {b / a:.4f} |")
    w("")
    ratios = sorted(new[(k, "rwtrim")]["clauses"] / new[(k, "rw")]["clauses"] for k in rk)
    same = sum(1 for x in ratios if x == 1.0)
    w(f"Per spec (the 300 rewriting specs), the ratio of clauses: median {ratios[len(ratios) // 2]:.4f}, smallest "
      f"{ratios[0]:.4f}, largest {ratios[-1]:.4f}; {same} specs unchanged (no rule left out, or none that changes the "
      "CNF).")
    w("")
    w("## 4. The decision rule (6.3)")
    w("")
    w(f"Pooled clauses at N = 5 over the {dec['specs']} rewriting specs: 9a-3 {fmt(dec['pooled_clauses_9a3'])}, "
      f"`rewriteTrim` on {fmt(dec['pooled_clauses_trim'])}, ratio {dec['ratio']:.4f}, against the threshold "
      f"{dec['threshold']}. " + ("The ratio is at most 0.9, so the 400 runs of 9a-3 are repeated with `rewriteTrim` on "
                                  "(section 5)." if dec["rerun"] else
                                  "The ratio is above 0.9, so the runs of 9a-3 are not repeated: `rewriteTrim` is "
                                  "accepted on the measurement and the tests, and milestone 9 goes on to 9b."))
    w("")
    runs = os.path.join(HERE, "runs", "results.jsonl")
    if dec["rerun"] and os.path.exists(runs):
        rerun_section(w, group, load(runs), {r["key"]: r for r in load(os.path.join(A3, "runs", "results.jsonl"))})
    text = "\n".join(out) + "\n"
    open(os.path.join(HERE, "TRIM.md"), "w").write(text)
    print(f"wrote eval/m9a4/TRIM.md ({len(out)} lines)")
    return 0


def rerun_section(w, group, rs, old):
    w("## 5. The rerun")
    w("")
    new = {r["key"]: r for r in rs}
    w("| group | runs | proved (9a-4) | proved (9a-3) | same N | other N | lost | gained |")
    w("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    rows = []
    for g, label in GROUPS:
        ks = [k for k in group if group[k] == g and k in new]
        p4 = [k for k in ks if new[k].get("outcome") == "proved"]
        p3 = [k for k in ks if old[k].get("outcome") == "proved"]
        same = [k for k in ks if k in p4 and k in p3 and new[k].get("N") == old[k].get("N")]
        oth = [k for k in ks if k in p4 and k in p3 and new[k].get("N") != old[k].get("N")]
        lost = [k for k in p3 if k not in p4]
        gained = [k for k in p4 if k not in p3]
        rows += [(k, "lost") for k in lost] + [(k, "gained") for k in gained] + [(k, "other N") for k in oth]
        w(f"| {label} | {len(ks)} | {len(p4)} | {len(p3)} | {len(same)} | {len(oth)} | {len(lost)} | {len(gained)} |")
    w("")
    if rows:
        w("| goal | difference | 9a-3 | 9a-4 |")
        w("| --- | --- | --- | --- |")
        for k, d in sorted(rows):
            a, b = old[k], new[k]
            w(f"| `{k}` | {d} | {a.get('outcome')} N={a.get('N')} | {b.get('outcome')} N={b.get('N')} |")
        w("")


if __name__ == "__main__":
    sys.exit(main())
