"""9b (M9_PLAN 5.3): write eval/m9b/bench.jsonl from Test/MathBench.lean.

One record per theorem: key, thm, area, statement (the signature as written, binders and
type, whitespace collapsed), H and label (from the comment line above the theorem).
Run once, before any 9b code; the manifest is committed with the benchmark."""
import json, re, sys

AREAS = {"logic": "logic", "order": "orders", "div": "divisibility", "parity": "divisibility",
         "set": "sets", "list": "lists"}

def main(src="Test/MathBench.lean", out="eval/m9b/bench.jsonl"):
    text = open(src).read()
    pat = re.compile(r"-- H: \[(.*?)\]  label: (\w+)\ntheorem (\w+)(.*?) := by", re.S)
    recs = []
    for m in pat.finditer(text):
        h, label, name, sig = m.groups()
        H = [s.strip() for s in h.split(",") if s.strip()]
        area = AREAS[name.split("_")[0]]
        recs.append({"key": f"bench:{name}", "thm": f"MathBench.{name}", "area": area,
                     "statement": " ".join(sig.split()), "H": H, "label": label})
    assert len(recs) == 40, len(recs)
    assert len({r["key"] for r in recs}) == 40
    for a in set(AREAS.values()):
        assert sum(r["area"] == a for r in recs) == 8, a
    with open(out, "w") as f:
        for r in recs:
            f.write(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n")
    print(f"{len(recs)} goals -> {out}")

if __name__ == "__main__":
    main(*sys.argv[1:])
