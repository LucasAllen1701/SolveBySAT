"""10a-2 step 4 (M10_PLAN 7.1): eval/m10/precompile/MEASURE.md from measure_interpreted.jsonl and measure_compiled.jsonl
(written by Measure.lean).

usage: python3 eval/m10/precompile/report.py

Per goal and N: the encoding's time (ms) and heartbeats (thousands, the unit of `maxHeartbeats`), interpreted and
compiled; the CNF (clauses) and whether the DIMACS text is the same both ways (its hash). The reach: the largest N the N
search gets to, from N = 1 (the N with R1's early exit excluded: the search does not try them), before
- the default `maxHeartbeats` (200000): compile + the encodings of N = 1 .. k, the heartbeats of the call;
- the default time limit (60 s): compile + the encodings + CaDiCaL's time on each of N = 1 .. k;
when no proof stops it first (the reach as a cost; `proof at` is where a real call stops, at the first SAT)."""
import json, os
D = os.path.dirname(os.path.abspath(__file__))
HB, T = 200000, 60000


def load(mode):
    rows = {}
    for l in open(os.path.join(D, f"measure_{mode}.jsonl")):
        r = json.loads(l)
        rows.setdefault(r["key"], {})[r["N"]] = r
    return rows


I, C = load("interpreted"), load("compiled")


def reach(g):
    hb, ms, k = g[0]["compile_hb"], g[0]["compile_ms"], 0
    hbk = tk = None
    for N in range(1, 11):
        r = g.get(N)
        if r is None or r.get("skipped"):
            break
        if r["answer"] == "early exit":
            continue
        hb += r["encode_hb"]
        ms += r["encode_ms"] + r["solve_ms"]
        if hbk is None and hb > HB:
            hbk = N - 1
        if tk is None and ms > T:
            tk = N - 1
    complete = all(not g.get(N, {}).get("skipped") and N in g for N in range(1, 11))
    fmt = lambda x: "10" if x is None and complete else (f"≥{max(n for n in g if n and not g[n].get('skipped'))}"
                                                        if x is None else str(x))
    return fmt(hbk), fmt(tk)


def proof_at(g):
    return next((str(N) for N in range(1, 11) if N in g and g[N].get("answer") == "sat"), "—")


out = ["# 10a-2: the encoding interpreted against compiled (M10_PLAN 7.1, step 4)", "",
       "Written by `eval/m10/precompile/report.py` from `measure_interpreted.jsonl` (`lake env lean`) and",
       "`measure_compiled.jsonl` (`lake lean`, the library precompiled), both from `Measure.lean`. Times in ms, heartbeats",
       "in thousands (the unit of `maxHeartbeats`); the encoding includes the DIMACS text, as in the call. `same`: the",
       "DIMACS text has the same hash both ways. A dash: not encoded (R1's early exit, or an earlier N over 120 s).", ""]
same_all, pairs = True, 0
summary = ["## Summary", "",
           "| goal | proof at N | N = 10 enc. ms interp. / comp. | N = 10 hb interp. / comp. | reach (200000 hb) interp. / comp. | reach (60 s) interp. / comp. |",
           "|---|---|---|---|---|---|"]
detail = []
for key in C:
    gi, gc = I.get(key, {}), C[key]
    ri, rc = reach(gi) if gi else ("?", "?"), reach(gc)
    ten_i, ten_c = gi.get(10, {}), gc.get(10, {})
    summary.append(f"| {key} | {proof_at(gc)} | {ten_i.get('encode_ms', '—')} / {ten_c.get('encode_ms', '—')} | "
                   f"{ten_i.get('encode_hb', '—')} / {ten_c.get('encode_hb', '—')} | {ri[0]} / {rc[0]} | {ri[1]} / {rc[1]} |")
    detail += [f"### {key}", "",
               f"compile: interpreted {gi.get(0, {}).get('compile_ms', '?')} ms, {gi.get(0, {}).get('compile_hb', '?')} hb; "
               f"compiled {gc[0]['compile_ms']} ms, {gc[0]['compile_hb']} hb", "",
               "| N | clauses | enc. ms interp. | enc. ms comp. | ratio | hb interp. | hb comp. | ratio | same | answer | solve ms |",
               "|---|---|---|---|---|---|---|---|---|---|---|"]
    for N in range(1, 11):
        a, b = gi.get(N, {}), gc.get(N, {})
        if b.get("answer") == "early exit" or "encode_ms" not in b:
            detail.append(f"| {N} | — | | | | | | | | {b.get('answer', '—')} | |")
            continue
        if "encode_ms" in a:
            pairs += 1
            same = a["dimacs_hash"] == b["dimacs_hash"] and a["clauses"] == b["clauses"]
            same_all &= same
            rm = f"{a['encode_ms'] / max(b['encode_ms'], 1):.0f}×"
            rh = f"{a['encode_hb'] / max(b['encode_hb'], 1):.1f}×"
            ia, ih, s = a["encode_ms"], a["encode_hb"], "yes" if same else "**NO**"
        else:
            ia = ih = rm = rh = "—"
            s = ""
        detail.append(f"| {N} | {b['clauses']} | {ia} | {b['encode_ms']} | {rm} | {ih} | {b['encode_hb']} | {rh} | {s} | "
                      f"{b['answer']} | {b['solve_ms']} |")
    detail.append("")
out += summary + ["", f"DIMACS text the same interpreted and compiled: {'yes' if same_all else 'NO'}, on {pairs} CNFs "
                  "encoded both ways.", "", "## Per goal and N", ""] + detail
open(os.path.join(D, "MEASURE.md"), "w").write("\n".join(out) + "\n")
print("\n".join(summary)); print(f"same: {same_all} ({pairs})")
