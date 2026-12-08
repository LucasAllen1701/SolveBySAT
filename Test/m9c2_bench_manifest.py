"""9c-2 (M9_PLAN 6.10): write eval/m9c2/bench3.jsonl from Test/MathBench3.lean, and check H and U against each proof.

9c's manifest script (Test/m9c_bench_manifest.py), extended to the listed principles. One record per theorem: key,
thm, area, statement (the signature as written, binders and type, whitespace collapsed), H, U (the listed principles),
label, count and its breakdown (from the comment lines above the theorem).

The checks:
- U is exactly the principles the proof names after `using`;
- every lemma in H is named in the theorem's proof, and every qualified constant the proof names is in H, except the
  principles named after `using`, the built-in rules and eliminations (`Or.inl`, `Or.inr`, `False.elim`; anonymous
  constructors are `Exists.intro`) and the constructors of the types, which are data, not lemmas;
- the count is the sum of its breakdown's top-level terms, and at most 10;
- 24 goals, 8 per area.
Run once, before any 9c-2 code; the manifest is committed with the benchmark."""
import json, re, sys

AREAS = {"strong": "strong induction", "two": "listed principles", "parity": "listed principles",
         "pos": "listed principles", "bag": "listed principles", "fin": "proof fields",
         "subtype": "proof fields", "vector": "proof fields"}
# `fin_induction` uses a listed principle on `Fin`; it is in area 2
AREA_OVERRIDE = {"fin_induction": "listed principles"}
BUILTIN = {"Or.inl", "Or.inr", "False.elim"}
CTORS = {"Bag.mk", "Fin.mk", "Subtype.mk", "Vector.mk"}


def top_sum(brk):
    """The sum of the top-level `name k` and `(…) k` terms of a breakdown's right-hand side."""
    depth, tot, i, rhs = 0, 0, 0, brk
    tokens = re.finditer(r"[()]|\b\d+\b", rhs)
    for t in tokens:
        s = t.group(0)
        if s == "(":
            depth += 1
        elif s == ")":
            depth -= 1
        elif depth == 0:
            tot += int(s)
    return tot


def main(src="Test/MathBench3.lean", out="eval/m9c2/bench3.jsonl"):
    text = open(src).read()
    pat = re.compile(r"-- H: \[(.*?)\]  U: \[(.*?)\]  label: ([\w+]+)\s*\n?(?:-- )?\s*count: (\d+) = (.*?)\n"
                     r"theorem (\w+)(.*?) := by\n(.*?)(?=\n\n|\nend )", re.S)
    recs, bad = [], []
    for m in pat.finditer(text):
        h, u, label, count, brk, name, sig, proof = m.groups()
        H = [s.strip() for s in h.split(",") if s.strip()]
        U = [s.strip() for s in u.split(",") if s.strip()]
        brk = " ".join(brk.replace("\n-- ", " ").split())
        area = AREA_OVERRIDE.get(name, AREAS[name.split("_")[0]])
        using = re.findall(r"\busing ([A-Za-z0-9_.']+)", proof)
        if sorted(set(using)) != sorted(U):
            bad.append(f"{name}: U {sorted(U)} but the proof uses {sorted(set(using))}")
        named = set(re.findall(r"\b([A-Z][A-Za-z0-9]*\.[a-z_][A-Za-z0-9_.']*)", proof))
        named -= BUILTIN | CTORS | set(using)
        if set(H) != named:
            bad.append(f"{name}: H {sorted(H)} but the proof names {sorted(named)}")
        if top_sum(brk) != int(count):
            bad.append(f"{name}: count {count} but the breakdown sums to {top_sum(brk)}")
        if int(count) > 10:
            bad.append(f"{name}: count {count} > 10")
        recs.append({"key": f"bench3:{name}", "thm": f"MathBench3.{name}", "area": area,
                     "statement": " ".join(sig.split()), "H": H, "U": U, "label": label, "count": int(count),
                     "breakdown": f"{count} = {brk}"})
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
    print(f"{len(recs)} goals -> {out}; H and U match every proof, every count matches its breakdown")
    return 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
