"""9c (M9_PLAN 6.8): write eval/m9c/bench2.jsonl from Test/MathBench2.lean, and check H against each proof.

One record per theorem: key, thm, area, statement (the signature as written, binders and type, whitespace
collapsed), H, label, count and its breakdown (from the comment lines above the theorem).

The check: every lemma in H is named in the theorem's proof, and every qualified constant the proof names is in H,
except the built-in rules and eliminations (`Or.inl`, `Or.inr`, `False.elim`; anonymous constructors are
`Exists.intro`) and the user-defined types' constructors, which are data, not lemmas.
Run once, before any 9c code; the manifest is committed with the benchmark."""
import json, re, sys

AREAS = {"cases": "case analysis", "nat": "induction on Nat", "gen": "generalised hypothesis", "list": "lists",
         "mynat": "user-defined types", "tree": "user-defined types", "pt": "user-defined types"}
BUILTIN = {"Or.inl", "Or.inr", "False.elim"}
CTORS = {"MyNat.z", "MyNat.s", "Tree.leaf", "Tree.node", "Pt.mk"}


def main(src="Test/MathBench2.lean", out="eval/m9c/bench2.jsonl"):
    text = open(src).read()
    pat = re.compile(r"-- H: \[(.*?)\]  label: ([\w+]+)\s*\n?(?:-- )?\s*count: (\d+) = (.*?)\ntheorem (\w+)(.*?) := by\n(.*?)(?=\n\n|\nend )",
                     re.S)
    recs, bad = [], []
    for m in pat.finditer(text):
        h, label, count, brk, name, sig, proof = m.groups()
        H = [s.strip() for s in h.split(",") if s.strip()]
        brk = " ".join(brk.replace("\n-- ", " ").split())
        area = AREAS[name.split("_")[0]]
        named = set(re.findall(r"\b([A-Z][A-Za-z0-9]*\.[a-z_][A-Za-z0-9_.']*)", proof))
        named -= BUILTIN | CTORS
        if set(H) != named:
            bad.append(f"{name}: H {sorted(H)} but the proof names {sorted(named)}")
        recs.append({"key": f"bench2:{name}", "thm": f"MathBench2.{name}", "area": area,
                     "statement": " ".join(sig.split()), "H": H, "label": label, "count": int(count),
                     "breakdown": f"{count} = {brk}"})
    assert len(recs) == 40, len(recs)
    assert len({r["key"] for r in recs}) == 40
    for a in sorted(set(AREAS.values())):
        assert sum(r["area"] == a for r in recs) == 8, (a, sum(r["area"] == a for r in recs))
    if bad:
        print("\n".join(bad))
        return 1
    with open(out, "w") as f:
        for r in recs:
            f.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")
    print(f"{len(recs)} goals -> {out}; H matches every proof")
    return 0


if __name__ == "__main__":
    sys.exit(main(*sys.argv[1:]))
