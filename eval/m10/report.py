#!/usr/bin/env python3
"""Milestone 10, stage 10c (M10_PLAN 4, amendment 7.3): eval/m10/FINAL.md from the data files alone.

  python3 eval/m10/report.py

Reads eval/m10/sample.tsv, specs_final.jsonl, specs_L1.jsonl, specs_L2.jsonl, the reference records ref_m7.jsonl
(milestone 7's final record of each sample goal), ref_L1.jsonl and ref_L2.jsonl (each study goal's record in its stage),
ref_check.jsonl (9a-5's strict_B), and the runs eval/m10/runs/<part>/results.jsonl for the parts check, off, defaults,
bang, L1 and L2, with peaks.jsonl of L1 and L2 (the slice's peak memory, one run per shard). The data guard: if a file
is missing, or a part lacks a result for one of its goals, it prints what is missing and exits 1, writing nothing. The
output depends only on the data (sorted everywhere, no times of day).
"""
import json, math, os, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.join(HERE, "runs")
OUTCOMES = ["proved", "no_proof_le_Nmax", "timeout", "crash", "goal_rejected", "limitation", "compile_error",
            "decoder_bug", "solver_error"]
KINDS = ["subst", "congr", "refl", "symm", "trans"]
ELIMS = ["Or.elim", "Exists.elim", "False.elim"]
M7 = {"A": (140, 3000), "B": (836, 3000)}   # EVAL.md, Q1: milestone 7's coverage of the whole population
SETTINGS = [("off", "every milestone 9 option off (milestone 8's tactic)"),
            ("defaults", "the defaults: iffEq, rewrite (eqTrans, rewriteTrim), cases"),
            ("bang", "solve_by_sat!: the defaults, then the second phase (rewriteMiddle, induction, its proof fields)")]
CUTS = [30, 60, 120, 300]


def load(p):
    return [json.loads(l) for l in open(p) if l.strip()]


def fmt(n):
    return f"{n:,}"


def pct(k, n):
    return f"{100 * k / n:.1f}%" if n else "–"


def wilson(k, n, z=1.959963984540054):
    if n == 0:
        return (0.0, 0.0)
    p = k / n
    d = 1 + z * z / n
    c = (p + z * z / (2 * n)) / d
    h = z * math.sqrt(p * (1 - p) / n + z * z / (4 * n * n)) / d
    return (max(0.0, c - h), min(1.0, c + h))


def ci(k, n):
    lo, hi = wilson(k, n)
    return f"{100 * lo:.1f}–{100 * hi:.1f}%"


def q(xs, f):
    """The nearest-rank quantile f of a list (deterministic)."""
    if not xs:
        return None
    xs = sorted(xs)
    return xs[max(0, min(len(xs) - 1, math.ceil(f * len(xs)) - 1))]


def secs(ms):
    return "–" if ms is None else f"{ms / 1000:.1f}"


def gb(mb):
    return "–" if mb is None else f"{mb / 1000:.1f}"


def peak(r):
    """A final-evaluation run's memory in MB: the larger of the Lean process's resident size at the goal's end
    (`rss_mb`) and the solver's peak at any N; a crash out of memory counts at the cap (24,000). Not `hwm_mb`: a shard
    of 50 goals runs in one process, whose high-water mark accumulates over its goals."""
    if r.get("outcome") == "crash" and r.get("cause") == "oom":
        return 24000
    xs = [r.get("rss_mb") or 0] + [x.get("solver_peak_mb") or 0 for x in r.get("per_N") or []]
    return max(xs) if any(xs) else None


def end_N(r):
    o = r.get("outcome")
    if o == "crash":
        return r.get("last_N")
    rows = r.get("per_N") or []
    return max((x.get("N", 0) for x in rows), default=r.get("N"))


def cell(r, nmax=10):
    o = r.get("outcome")
    if o == "proved":
        return f"proved N = {r['N']}"
    if o == "no_proof_le_Nmax":
        return f"no proof ≤ {nmax}"
    if o == "crash":
        return f"crash ({r.get('cause', '?')}) at N = {r.get('last_N')}"
    if o == "timeout":
        return f"timeout ({r.get('timeout_kind') or 'watchdog'}) at N = {end_N(r)}"
    return o


def short(o):
    return {"no_proof_le_Nmax": "no proof", "goal_rejected": "rejected"}.get(o, o)


def answers(r):
    """{N: True (a proof exists) | False (none)} from a record's per-N rows."""
    out = {}
    for x in r.get("per_N") or []:
        v = x.get("result")
        if v in ("sat", "proved"):
            out[x["N"]] = True
        elif v in ("unsat", "early_exit"):
            out[x["N"]] = False
    return out


def regressions(ref, now, keys):
    """The goals with an N where the reference found a proof and this run answered none (4.1's stop rule)."""
    bad = []
    for k in keys:
        a, b = answers(ref[k]), answers(now[k])
        if any(a[n] and not b[n] for n in set(a) & set(b)):
            bad.append(k)
    return bad


def max_call(r):
    xs = [x.get("solve_s") or 0 for x in r.get("per_N") or []]
    return f"{max(xs):.1f}" if xs else "–"


# ---------------------------------------------------------------- the data guard

def guard():
    need = ["sample.tsv", "specs_final.jsonl", "specs_L1.jsonl", "specs_L2.jsonl", "ref_m7.jsonl", "ref_L1.jsonl",
            "ref_L2.jsonl", "ref_check.jsonl"]
    need += [f"runs/{p}/results.jsonl" for p in ("check", "off", "defaults", "bang", "L1", "L2")]
    need += [f"runs/{p}/peaks.jsonl" for p in ("L1", "L2")]
    miss = [n for n in need if not os.path.exists(os.path.join(HERE, n))]
    if miss:
        return [f"missing: eval/m10/{n}" for n in miss]
    msgs = []
    fin = [s["key"] for s in load(os.path.join(HERE, "specs_final.jsonl"))]
    res = {p: {r["key"]: r for r in load(os.path.join(RUNS, p, "results.jsonl"))}
           for p in ("check", "off", "defaults", "bang", "L1", "L2")}
    want = {"off": fin, "defaults": fin,
            "bang": [k for k in fin if k in res["defaults"] and res["defaults"][k].get("outcome") != "proved"],
            "check": [r["key"] for r in load(os.path.join(HERE, "ref_check.jsonl"))],
            "L1": [s["key"] for s in load(os.path.join(HERE, "specs_L1.jsonl"))],
            "L2": [s["key"] for s in load(os.path.join(HERE, "specs_L2.jsonl"))]}
    for p, ks in want.items():
        lack = [k for k in ks if k not in res[p]]
        if lack:
            msgs.append(f"runs/{p}: {len(lack)} of {len(ks)} goals without a result (first: {lack[0]})")
    for n, ks in (("ref_m7.jsonl", fin), ("ref_L1.jsonl", want["L1"]), ("ref_L2.jsonl", want["L2"])):
        have = {r["key"] for r in load(os.path.join(HERE, n))}
        if set(ks) - have:
            msgs.append(f"{n}: {len(set(ks) - have)} goals without a record")
    for p in ("L1", "L2"):
        have = {k for r in load(os.path.join(RUNS, p, "peaks.jsonl")) for k in r.get("keys", [])}
        if set(want[p]) - have:
            msgs.append(f"runs/{p}/peaks.jsonl: {len(set(want[p]) - have)} goals without a peak")
    return msgs


# ---------------------------------------------------------------- the report

def main():
    msgs = guard()
    if msgs:
        print("eval/m10/report.py: the data is incomplete; nothing written (the data is on tag m10-data; see "
              "eval/README.md).")
        for m in msgs:
            print("  " + m)
        return 1
    tier = {}
    for line in open(os.path.join(HERE, "sample.tsv")):
        t, k = line.rstrip("\n").split("\t")
        tier[k] = t
    fin = [s["key"] for s in load(os.path.join(HERE, "specs_final.jsonl"))]
    R = {p: {r["key"]: r for r in load(os.path.join(RUNS, p, "results.jsonl"))}
         for p in ("check", "off", "defaults", "bang", "L1", "L2")}
    m7 = {r["key"]: r for r in load(os.path.join(HERE, "ref_m7.jsonl"))}
    # the bang setting as a call sees it: the defaults' record if they proved it, else the second phase's
    bang = {k: (R["defaults"][k] if R["defaults"][k].get("outcome") == "proved" else R["bang"][k]) for k in fin}
    bang_ms = {k: (R["defaults"][k].get("total_ms") or 0) + (R["bang"][k].get("total_ms") or 0 if k in R["bang"] else 0)
               for k in fin}
    S = {"off": R["off"], "defaults": R["defaults"], "bang": bang}
    o = []
    w = o.append
    w("# Milestone 10, stage 10c: the final evaluation and the limits study")
    w("")
    w("M10_PLAN 4 with amendment 7.3, on the milestone 10 machine (Intel Core i5-10400, 31 GiB, no swap). Written by")
    w("`eval/m10/report.py` from the data files alone. Stop rules of 4.1 (decoder failure or internal error; at an N")
    w("both answered, off SAT and defaults UNSAT, or defaults SAT and the second phase UNSAT): checked live by the")
    w("driver in every part.")
    w("")
    # ------------------------------------------------ 0: the consistency check
    ref = {r["key"]: r for r in load(os.path.join(HERE, "ref_check.jsonl"))}
    chk = R["check"]
    both = sorted(k for k in ref if ref[k].get("outcome") == "proved" and chk[k].get("outcome") == "proved")
    t_here = sum(chk[k]["total_ms"] for k in both)
    t_there = sum(ref[k]["total_ms"] for k in both)
    dis = 0
    for k in ref:
        a = {x["N"]: x.get("result") for x in ref[k].get("per_N") or [] if x.get("result") in ("sat", "unsat", "proved", "early_exit")}
        b = {x["N"]: x.get("result") for x in chk[k].get("per_N") or [] if x.get("result") in ("sat", "unsat", "proved", "early_exit")}
        yes = lambda v: v in ("sat", "proved")
        dis += sum(1 for n in set(a) & set(b) if yes(a[n]) != yes(b[n]))
    w("## 0. The consistency check (4.1)")
    w("")
    w(f"9a-5's `strict_B` ({len(ref)} runs) rerun here at its settings and a 10 GB cap.")
    w("")
    w("| outcome | 9a-5's machine | this machine |")
    w("| --- | ---: | ---: |")
    ca, cb = Counter(r["outcome"] for r in ref.values()), Counter(r["outcome"] for r in chk.values())
    for oc in OUTCOMES:
        if ca[oc] or cb[oc]:
            w(f"| {short(oc)} | {ca[oc]} | {cb[oc]} |")
    w("")
    w(f"- N answered on both machines with different answers: **{dis}**.")
    w(f"- Speed: on the {len(both)} goals proved on both, `total_ms` sums to {t_here / 1000:.1f} s here and "
      f"{t_there / 1000:.1f} s there: a ratio of **{t_there / t_here:.2f}**.")
    w("")
    # ------------------------------------------------ 1: coverage
    w("## 1. Coverage (4.1)")
    w("")
    w("The sample: 300 Tier A and 300 Tier B goals of milestone 7's population (`eval/m10/sample.tsv`), each with its")
    w("oracle H; N from 1 to 10; solver 20 s per call, N loop 120 s, watchdog 300 s, 24 GB. Wilson 95% intervals.")
    w("")
    w("| setting | Tier A proved | 95% interval | Tier B proved | 95% interval | both tiers |")
    w("| --- | ---: | ---: | ---: | ---: | ---: |")
    for t in "AB":
        pass
    k7, n7 = M7["A"], M7["B"]
    w(f"| milestone 7, the whole population (EVAL.md) | {fmt(M7['A'][0])} of {fmt(M7['A'][1])} ({pct(*M7['A'])}) | "
      f"{ci(*M7['A'])} | {fmt(M7['B'][0])} of {fmt(M7['B'][1])} ({pct(*M7['B'])}) | {ci(*M7['B'])} | "
      f"{pct(M7['A'][0] + M7['B'][0], 6000)} |")
    rows = [("milestone 7's records of this sample", m7)] + [(f"**{p}**", S[p]) for p, _ in SETTINGS]
    for name, d in rows:
        ka = sum(1 for k in fin if tier[k] == "A" and d[k].get("outcome") == "proved")
        kb = sum(1 for k in fin if tier[k] == "B" and d[k].get("outcome") == "proved")
        w(f"| {name} | {ka} of 300 ({pct(ka, 300)}) | {ci(ka, 300)} | {kb} of 300 ({pct(kb, 300)}) | {ci(kb, 300)} | "
          f"{ka + kb} of 600 ({pct(ka + kb, 600)}) |")
    w("")
    for p, desc in SETTINGS:
        w(f"- **{p}**: {desc}.")
    w("- Milestone 7's limits were the same; its records of this sample include its memory crashes at 2.5 GB.")
    w("")
    w("### Outcomes")
    w("")
    w("| outcome | tier | milestone 7 | off | defaults | bang |")
    w("| --- | --- | ---: | ---: | ---: | ---: |")
    for oc in OUTCOMES:
        for t in "AB":
            cs = [sum(1 for k in fin if tier[k] == t and d[k].get("outcome") == oc) for d in (m7, S["off"], S["defaults"], S["bang"])]
            if any(cs):
                w(f"| {short(oc)} | {t} | " + " | ".join(str(c) for c in cs) + " |")
    w("")
    w("Timeouts by the limit that ended them (solver: a call's 20 s; loop: the N loop's 120 s; watchdog: 300 s):")
    w("")
    w("| setting | solver | loop | watchdog |")
    w("| --- | ---: | ---: | ---: |")
    for p, _ in SETTINGS:
        c = Counter(S[p][k].get("timeout_kind") or "watchdog" for k in fin if S[p][k].get("outcome") == "timeout")
        w(f"| {p} | {c['solver']} | {c['loop']} | {c['watchdog']} |")
    w("")
    # ------------------------------------------------ 2: transitions
    w("## 2. Transitions between settings (4.1)")
    w("")

    def matrix(a, b, na, nb, keys):
        c = Counter((a[k].get("outcome"), b[k].get("outcome")) for k in keys)
        cols = [x for x in OUTCOMES if any(c[(y, x)] for y in OUTCOMES)]
        w(f"| {na} ↓ / {nb} → | " + " | ".join(short(x) for x in cols) + " | total |")
        w("| --- | " + " | ".join("---:" for _ in cols) + " | ---: |")
        for y in OUTCOMES:
            if any(c[(y, x)] for x in cols):
                w(f"| {short(y)} | " + " | ".join(str(c[(y, x)]) for x in cols) + f" | {sum(c[(y, x)] for x in cols)} |")
        w("")

    w("### Milestone 7 → off")
    w("")
    matrix(m7, S["off"], "milestone 7", "off", fin)
    w("### off → defaults")
    w("")
    matrix(S["off"], S["defaults"], "off", "defaults", fin)
    lost = sorted(k for k in fin if S["off"][k].get("outcome") == "proved" and S["defaults"][k].get("outcome") != "proved")
    w(f"Proved with off and not with the defaults: {len(lost)}.")
    for k in lost:
        w(f"- `{k}`: off {cell(S['off'][k])}, defaults {cell(S['defaults'][k])}")
    nlow = sum(1 for k in fin if S["off"][k].get("outcome") == "proved" and S["defaults"][k].get("outcome") == "proved"
               and S["defaults"][k]["N"] < S["off"][k]["N"])
    nhigh = sum(1 for k in fin if S["off"][k].get("outcome") == "proved" and S["defaults"][k].get("outcome") == "proved"
                and S["defaults"][k]["N"] > S["off"][k]["N"])
    w(f"Proved by both: at a lower N with the defaults {nlow}, at a higher N {nhigh}.")
    w("")
    rg = regressions(S["off"], S["defaults"], fin)
    w(f"Goals with an N that off answered SAT and the defaults UNSAT (4.1's stop rule): {len(rg)}.")
    w("")
    w("### defaults → the second phase (the goals the defaults did not prove)")
    w("")
    bk = sorted(R["bang"])
    matrix(R["defaults"], R["bang"], "defaults", "second phase", bk)
    rg = regressions(R["defaults"], R["bang"], bk)
    w(f"Goals with an N that the defaults answered SAT and the second phase UNSAT (4.1's stop rule): {len(rg)}.")
    w("")
    gain = sorted(k for k in bk if R["bang"][k].get("outcome") == "proved")
    w(f"Proved by the second phase: {len(gain)}.")
    for k in gain:
        r = R["bang"][k]
        w(f"- `{k}` (Tier {tier[k]}): {cell(r)}; defaults {cell(R['defaults'][k])}; second phase "
          f"{secs(r.get('total_ms'))} s")
    w("")
    # ------------------------------------------------ 3: proved at N
    w("## 3. Proved at N (4.1)")
    w("")
    w("| setting | tier | " + " | ".join(f"N = {n}" for n in range(1, 11)) + " | median |")
    w("| --- | --- | " + " | ".join("---:" for _ in range(10)) + " | ---: |")
    for name, d in [("milestone 7", m7)] + [(p, S[p]) for p, _ in SETTINGS]:
        for t in "AB":
            ns = [d[k]["N"] for k in fin if tier[k] == t and d[k].get("outcome") == "proved"]
            c = Counter(ns)
            w(f"| {name} | {t} | " + " | ".join(str(c[n]) for n in range(1, 11)) + f" | {q(ns, 0.5) or '–'} |")
    w("")
    # ------------------------------------------------ 4: certified answers
    w("## 4. Certified \"no proof ≤ 10\" answers (4.1)")
    w("")
    w("A goal whose every N from 1 to 10 was answered UNSAT (or excluded before encoding): no proof of at most 10 nodes")
    w("exists with its H and the setting's options.")
    w("")
    w("| setting | Tier A | Tier B | both |")
    w("| --- | ---: | ---: | ---: |")
    for name, d in [("milestone 7", m7)] + [(p, S[p]) for p, _ in SETTINGS]:
        ca = sum(1 for k in fin if tier[k] == "A" and d[k].get("outcome") == "no_proof_le_Nmax")
        cb = sum(1 for k in fin if tier[k] == "B" and d[k].get("outcome") == "no_proof_le_Nmax")
        w(f"| {name} | {ca} | {cb} | {ca + cb} |")
    w("")
    w("For bang, the answer is the second phase's (with more rules than the defaults).")
    w("")
    # ------------------------------------------------ 5: time and peak memory
    w("## 5. Time and peak memory (4.1)")
    w("")
    w("Time: the run's `total_ms` (the call, from the goal to its end); for bang, the defaults' time plus the second")
    w("phase's. Memory: the larger of the Lean process's resident size at the goal's end and the solver's peak at any N")
    w("(the process's high-water mark is not per goal: a shard of 50 goals shares one process); an out-of-memory crash")
    w("counts at 24 GB. For bang, the larger of its two phases.")
    w("")
    w("| setting | runs | proofs: median s | p90 s | max s | all runs: median s | p90 s | total h |")
    w("| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |")
    for p, _ in SETTINGS:
        tm = (lambda k: bang_ms[k]) if p == "bang" else (lambda k, p=p: S[p][k].get("total_ms") or 0)
        pr = [tm(k) for k in fin if S[p][k].get("outcome") == "proved"]
        al = [tm(k) for k in fin]
        w(f"| {p} | {len(fin)} | {secs(q(pr, .5))} | {secs(q(pr, .9))} | {secs(max(pr) if pr else None)} | "
          f"{secs(q(al, .5))} | {secs(q(al, .9))} | {sum(al) / 3.6e6:.1f} |")
    w("")
    w("| setting | memory: median GB | p90 GB | max GB | runs over 2.5 GB | over 10 GB | out-of-memory crashes |")
    w("| --- | ---: | ---: | ---: | ---: | ---: | ---: |")
    for p, _ in SETTINGS:
        if p == "bang":
            pk = [max(peak(R["defaults"][k]) or 0, peak(R["bang"][k]) or 0) if k in R["bang"] else peak(R["defaults"][k]) or 0
                  for k in fin]
        else:
            pk = [peak(S[p][k]) or 0 for k in fin]
        oom = sum(1 for k in fin if (R["bang"].get(k, {}) if p == "bang" else S[p][k]).get("cause") == "oom")
        w(f"| {p} | {gb(q(pk, .5))} | {gb(q(pk, .9))} | {gb(max(pk))} | {sum(1 for x in pk if x > 2500)} | "
          f"{sum(1 for x in pk if x > 10000)} | {oom} |")
    w("")
    w("Largest CNF encoded per run (variables and clauses at its last N), median and max:")
    w("")
    w("| setting | runs encoded | vars: median | max | clauses: median | max |")
    w("| --- | ---: | ---: | ---: | ---: | ---: |")
    for p in ("off", "defaults", "bang"):
        d = R[p]
        rr = [r for r in d.values() if r.get("per_N")]
        vs = [max(x.get("vars") or 0 for x in r["per_N"]) for r in rr]
        cs = [max(x.get("clauses") or 0 for x in r["per_N"]) for r in rr]
        lab = "bang (second phase)" if p == "bang" else p
        w(f"| {lab} | {len(rr)} | {fmt(q(vs, .5) or 0)} | {fmt(max(vs, default=0))} | {fmt(q(cs, .5) or 0)} | "
          f"{fmt(max(cs, default=0))} |")
    w("")
    # ------------------------------------------------ 6: rules used
    w("## 6. Rules used, by kind (4.1)")
    w("")
    w("Among the proofs of each part: how many proofs use a rule of each kind (and the uses in all). Rewriting rules")
    w("(`rules_used_by`), the eliminations of `cases`, `propext` (from `iffEq`), and the second phase's induction.")
    w("")
    parts = [("defaults", R["defaults"]), ("bang (second phase)", R["bang"]), ("L1", R["L1"]), ("L2", R["L2"])]
    w("| part | proofs | " + " | ".join(KINDS) + " | " + " | ".join(ELIMS) + " | propext | induction | IH | em | byContra |")
    w("| --- | ---: | " + " | ".join("---:" for _ in KINDS + ELIMS) + " | ---: | ---: | ---: | ---: | ---: |")
    for name, d in parts:
        pr = [r for r in d.values() if r.get("outcome") == "proved"]
        cells = []
        for kd in KINDS:
            us = [sum((r.get("rules_used_by") or {}).get(kd, {}).values()) for r in pr]
            cells.append(f"{sum(1 for u in us if u)} ({sum(us)})")
        for e in ELIMS:
            us = [(r.get("elims_used") or {}).get(e, 0) for r in pr]
            cells.append(f"{sum(1 for u in us if u)} ({sum(us)})")
        pu = [r.get("propext_used") or 0 for r in pr]
        cells.append(f"{sum(1 for u in pu if u)} ({sum(pu)})")
        iu = [len(r.get("induct_used") or []) for r in pr]
        cells.append(f"{sum(1 for u in iu if u)} ({sum(iu)})")
        hu = [r.get("ih_used") or 0 for r in pr]
        cells.append(f"{sum(1 for u in hu if u)} ({sum(hu)})")
        eu = [r.get("em_used") or 0 for r in pr]
        cells.append(f"{sum(1 for u in eu if u)} ({sum(eu)})")
        cu = [r.get("contra_used") or 0 for r in pr]
        cells.append(f"{sum(1 for u in cu if u)} ({sum(cu)})")
        w(f"| {name} | {len(pr)} | " + " | ".join(cells) + " |")
    w("")
    nr = sum(1 for r in R["defaults"].values() if r.get("outcome") == "proved" and not r.get("rules_used")
             and not (r.get("elims_used") or {}) and not r.get("propext_used"))
    w(f"Proofs of the defaults that use none of these: {nr} of "
      f"{sum(1 for r in R['defaults'].values() if r.get('outcome') == 'proved')}.")
    w("")
    # ------------------------------------------------ 7: the limits study
    w("## 7. The limits study (4.2)")
    w("")
    w("Solver 300 s per call, N loop 1,800 s, watchdog 3,600 s, 24 GB, N from 1 to 12; each goal in its stage's")
    w("setting. Stage: the goal's record in its stage (L1: 9b's `B_all` with 9b-m's memory reruns, 9c's `B2_rwci`,")
    w("9b-2's `B4_rwcbcci`; L2: 9a-5's `strict_R`), at 20 s, 120 s, N ≤ 10. Time: `total_ms`, the call from the goal to")
    w("its end. Largest call: the longest single solver call. Peak: the run's slice (`peaks.jsonl`).")
    w("")
    study = {}
    for g in ("L1", "L2"):
        refs = {r["key"]: r for r in load(os.path.join(HERE, f"ref_{g}.jsonl"))}
        pk = {}
        for r in load(os.path.join(RUNS, g, "peaks.jsonl")):
            for k in r.get("keys", []):
                pk[k] = max(pk.get(k, 0), r.get("peak_mb") or 0)
        keys = [s["key"] for s in load(os.path.join(HERE, f"specs_{g}.jsonl"))]
        study[g] = (keys, refs, pk)
        w(f"### {g}" + (" (benchmark goals not proved with every useful option)" if g == "L1"
                        else " (9a-5's strict_R goals that ended at a limit)"))
        w("")
        c = Counter(R[g][k].get("outcome") for k in keys)
        w("Outcomes: " + ", ".join(f"{short(oc)} {c[oc]}" for oc in OUTCOMES if c[oc]) + f" (of {len(keys)}).")
        w("")
        w("| goal | stage | now | time s | largest call s | peak GB |")
        w("| --- | --- | --- | ---: | ---: | ---: |")
        for k in sorted(keys):
            r = R[g][k]
            w(f"| `{k}` | {cell(refs[k])} | {cell(r, 12)} | {secs(r.get('total_ms') if 'total_ms' in r else (r.get('elapsed_s') or 0) * 1000)} | "
              f"{max_call(r)} | {gb(pk.get(k))} |")
        w("")
    # impatience
    w("### Which limits were only impatience")
    w("")
    w("A stage limit (a timeout, or a memory crash) was only impatience if, with the longer limits, the goal is proved")
    w("at an N ≤ 10 (the stage's range) or answered \"no proof\" for every N ≤ 10 it had not reached.")
    w("")
    w("| group | stage outcome | proved, N ≤ 10 | proved, N = 11 or 12 | no proof ≤ 12 | still a timeout | crash | goals |")
    w("| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |")
    tot = Counter()
    for g in ("L1", "L2"):
        keys, refs, _ = study[g]
        for so in ("timeout", "crash", "no_proof_le_Nmax"):
            ks = [k for k in keys if refs[k].get("outcome") == so]
            if not ks:
                continue
            c = Counter()
            for k in ks:
                r = R[g][k]
                oc = r.get("outcome")
                if oc == "proved":
                    c["p10" if r["N"] <= 10 else "p12"] += 1
                elif oc == "no_proof_le_Nmax":
                    c["np"] += 1
                elif oc == "timeout":
                    # a no-proof answer for every N up to 10 counts as an answer within the stage's range
                    c["to10" if (end_N(r) or 0) > 10 and all(x.get("result") in ("unsat", "early_exit") for x in r.get("per_N") or [] if x["N"] <= 10) else "to"] += 1
                else:
                    c["cr"] += 1
            if so != "no_proof_le_Nmax":
                tot += c
                tot["n"] += len(ks)
            w(f"| {g} | {short(so)} | {c['p10']} | {c['p12']} | {c['np']} | {c['to'] + c['to10']}"
              + (f" ({c['to10']} with no proof ≤ 10)" if c["to10"] else "") + f" | {c['cr']} | {len(ks)} |")
    w("")
    imp = tot["p10"] + tot["np"] + tot["to10"]
    w(f"- Of the {tot['n']} goals that ended at a limit in their stage, **{imp}** limits were only impatience: "
      f"{tot['p10']} proved at N ≤ 10, {tot['np'] + tot['to10']} answered \"no proof\" for every N ≤ 10. "
      f"{tot['p12']} more are proved at N = 11 or 12. "
      f"{tot['to']} still end at a time limit before answering every N ≤ 10, and {tot['cr']} at the memory cap.")
    w("")
    # what time limit would have proved what share
    w("### What time limit would have proved what share")
    w("")
    w("The time to proof of every proof of the study (the whole call, as `timeout` limits it), against a limit:")
    w("")
    w("| group | proofs | " + " | ".join(f"≤ {c} s" for c in CUTS) + " | longest |")
    w("| --- | ---: | " + " | ".join("---:" for _ in CUTS) + " | ---: |")
    allp = []
    for g in ("L1", "L2", "both"):
        if g == "both":
            pr = allp
        else:
            keys = study[g][0]
            pr = [R[g][k]["total_ms"] for k in keys if R[g][k].get("outcome") == "proved"]
            allp = allp + pr
        w(f"| {g} | {len(pr)} | " + " | ".join(f"{sum(1 for x in pr if x <= c * 1000)} ({pct(sum(1 for x in pr if x <= c * 1000), len(pr))})" for c in CUTS)
          + f" | {secs(max(pr) if pr else None)} |")
    w("")
    w("With the final evaluation's proofs, at its limits (the setting's proofs within each time):")
    w("")
    w("| setting | proofs | " + " | ".join(f"≤ {c} s" for c in CUTS) + " |")
    w("| --- | ---: | " + " | ".join("---:" for _ in CUTS) + " |")
    for p, _ in SETTINGS:
        tm = (lambda k: bang_ms[k]) if p == "bang" else (lambda k, p=p: S[p][k].get("total_ms") or 0)
        pr = [tm(k) for k in fin if S[p][k].get("outcome") == "proved"]
        w(f"| {p} | {len(pr)} | " + " | ".join(f"{sum(1 for x in pr if x <= c * 1000)} ({pct(sum(1 for x in pr if x <= c * 1000), len(pr))})" for c in CUTS) + " |")
    w("")
    w("The time of each study proof, in order:")
    w("")
    w("| goal | group | N | time s | largest call s | stage |")
    w("| --- | --- | ---: | ---: | ---: | --- |")
    rows = []
    for g in ("L1", "L2"):
        keys, refs, _ = study[g]
        for k in keys:
            r = R[g][k]
            if r.get("outcome") == "proved":
                rows.append((r["total_ms"], k, g, r["N"], max_call(r), cell(refs[k])))
    for ms, k, g, n, mc, st in sorted(rows):
        w(f"| `{k}` | {g} | {n} | {secs(ms)} | {mc} | {st} |")
    w("")
    with open(os.path.join(HERE, "FINAL.md"), "w") as f:
        f.write("\n".join(o) + "\n")
    print("eval/m10/FINAL.md written")
    return 0


if __name__ == "__main__":
    sys.exit(main())
