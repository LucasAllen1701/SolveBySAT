"""9b-2 (M9_PLAN 6.12): write eval/m9b2/bench4.jsonl from Test/MathBench4.lean, and check it against each proof.

9c-2's manifest script (Test/m9c2_bench_manifest.py), adapted to the classical benchmark. One record per theorem:
key, thm, area, statement (the signature as written, binders and type, whitespace collapsed), H, label, count and
its breakdown, and for a case split the proposition split on (`split`), whether it is a `byCases` candidate under
6.12's rule (`candidate`) and the reason (`candidate_reason`); both null for the other goals.

The checks:
- every lemma in H is named in the theorem's proof, and every qualified constant the proof names is in H, except the
  classical rules themselves (`Classical.byContradiction`) and the built-in rules and eliminations (`Or.inl`,
  `Or.inr`, `Or.elim`, `False.elim`; anonymous constructors are `Exists.intro`);
- the label names `byContra` exactly when the proof uses `Classical.byContradiction`, `byCases` exactly when it uses
  `by_cases`, and `induction` exactly when it uses `induction`;
- a goal has a `split` line exactly when its proof uses `by_cases`, and the proposition is the one after `by_cases h :`;
- the count is the sum of its breakdown's top-level terms, and at most 10;
- 24 goals, 8 per area.
Run once, before any 9b-2 code; the manifest is committed with the benchmark."""
import json, re, sys

AREAS = {"contra": "proof by contradiction", "split": "case splits on a proposition",
         "mixed": "classical proofs combined"}
BUILTIN = {"Or.inl", "Or.inr", "Or.elim", "False.elim", "Classical.byContradiction"}


def top_sum(brk):
    """The sum of the top-level `name k` and `(…) k` terms of a breakdown's right-hand side."""
    depth, tot = 0, 0
    for t in re.finditer(r"[()]|\b\d+\b", brk):
        s = t.group(0)
        if s == "(":
            depth += 1
        elif s == ")":
            depth -= 1
        elif depth == 0:
            tot += int(s)
    return tot


def main(src="Test/MathBench4.lean", out="eval/m9b2/bench4.jsonl"):
    text = open(src).read()
    pat = re.compile(r"-- H: \[(.*?)\]  label: ([\w+]+)\n-- count: (\d+) = (.*?)\n"
                     r"(?:-- split: (.*?)  candidate: (yes|no) \((.*?)\)\n)?"
                     r"theorem (\w+)(.*?) := by\n(.*?)(?=\n\n|\nend )", re.S)
    recs, bad = [], []
    for m in pat.finditer(text):
        h, label, count, brk, split, cand, reason, name, sig, proof = m.groups()
        H = [s.strip() for s in h.split(",") if s.strip()]
        brk = " ".join(brk.replace("\n-- ", " ").split())
        area = AREAS[name.split("_")[0]]
        named = set(re.findall(r"\b([A-Z][A-Za-z0-9]*\.[a-z_][A-Za-z0-9_.']*)", proof)) - BUILTIN
        if set(H) != named:
            bad.append(f"{name}: H {sorted(H)} but the proof names {sorted(named)}")
        parts = set(label.split("+"))
        uses = {"byContra": "Classical.byContradiction" in proof, "byCases": "by_cases" in proof,
                "induction": re.search(r"\binduction\b", proof) is not None}
        for k, v in uses.items():
            if (k in parts) != v:
                bad.append(f"{name}: label {label} but {k} used: {v}")
        bc = re.findall(r"by_cases \w+ : (.*?)\n", proof)
        if bool(bc) != (split is not None):
            bad.append(f"{name}: by_cases {bc} but split line {split!r}")
        if bc and [" ".join(split.split())] != [" ".join(b.split()) for b in bc]:
            bad.append(f"{name}: split {split!r} but by_cases on {bc}")
        if top_sum(brk) != int(count):
            bad.append(f"{name}: count {count} but the breakdown sums to {top_sum(brk)}")
        if int(count) > 10:
            bad.append(f"{name}: count {count} > 10")
        recs.append({"key": f"bench4:{name}", "thm": f"MathBench4.{name}", "area": area,
                     "statement": " ".join(sig.split()), "H": H, "label": label, "count": int(count),
                     "breakdown": f"{count} = {brk}", "split": split,
                     "candidate": None if cand is None else cand == "yes", "candidate_reason": reason})
    assert len(recs) == 24, len(recs)
    assert len({r["key"] for r in recs}) == 24
    for a in sorted(set(AREAS.values())):
        assert sum(r["area"] == a for r in recs) == 8, (a, sum(r["area"] == a for r in recs))
    if bad:
        print("\n".join(bad))
        return 1
    with open(out, "w") as f:
        for r in recs:
            f.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")
    print(f"{len(recs)} goals -> {out}; H, labels and splits match every proof, every count matches its breakdown")
    return 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
