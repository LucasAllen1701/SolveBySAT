"""10d-fix step 2.4: per declaration, the diagnostics the server published, in order, with times.

usage: python3 eval/m10/fix/display.py DIAG.jsonl DECLS.json
DECLS.json: {"name": [first line, last line], ...}. For each declaration, prints each change of its state (proof
offered, error, info lines only, nothing), and flags every point where it showed a "Try this" that its final state
does not have."""
import json, sys
pubs = [json.loads(l) for l in open(sys.argv[1])]
decls = json.load(open(sys.argv[2]))
def state(ds):
    if not ds: return "nothing"
    sev = {1: "error", 2: "warning", 3: "info", 4: "hint"}
    parts = []
    if any("Try this" in d["message"] or "Try these" in d["message"] for d in ds): parts.append("PROOF (Try this)")
    for d in ds:
        if d["severity"] == 1: parts.append("error: " + d["message"].split("\n")[0][:110])
    if any("sorry" in d["message"] for d in ds): parts.append("uses sorry")
    if not parts:
        last = [d["message"].split("\n")[0][:70] for d in ds][-1]
        parts.append(f"{len(ds)} info line(s), last: {last}")
    return "; ".join(parts)
flags = []
for name, (lo, hi) in decls.items():
    print(f"== {name} (lines {lo}-{hi})")
    prev = None; hist = []
    for p in pubs:
        ds = [d for d in p["diagnostics"] if lo <= d["line"] <= hi]
        s = state(ds)
        if s != prev:
            print(f"  {p['t']:8.2f}s v{p['version']}: {s}")
            hist.append((p["t"], p["version"], s)); prev = s
    # the call's final state: the last state before it was replaced by `sorry` (or the last state)
    calls = [h for h in hist if "uses sorry" not in h[2]]
    final = calls[-1][2] if calls else "nothing"
    for i, (t, v, s) in enumerate(calls):
        if "PROOF" in s and "PROOF" not in final:
            flags.append(f"{name}: a proof shown at {t:.2f}s (v{v}); the call's final state: {final}")
        if "PROOF" in s and any("error" in s2 and "PROOF" not in s2 for (_, _, s2) in calls[i + 1:]):
            flags.append(f"{name}: a proof shown at {t:.2f}s (v{v}), then an error with the call unchanged or re-run")
print("\n== proof messages the call's final state (before `sorry`) does not have, or followed by an error")
print("\n".join(flags) if flags else "none")
