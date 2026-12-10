#!/usr/bin/env python3
"""Milestone 7b driver (EVAL_PLAN §3, §5, §10.3, §10.4).

  eval_driver.py specs named|pilot|full OUT.jsonl     write a spec file
  eval_driver.py run SPECS.jsonl OUTDIR [--shard-size K] [--cap-mb M] [--watchdog S]
                [--after-shard CMD] [--min-free-mb F]

`run` executes the specs in shards of K goals, one shard process at a time, in a per-run
slice whose memory cap (MemoryMax=M, MemorySwapMax=0) covers the shard, the solver and
everything else of the run together. Only one driver may run at a time (eval/.driver.lock);
shards die with the driver (PR_SET_PDEATHSIG); solver inputs go to OUTDIR/tmp on disk. OUTDIR gets results.jsonl (one line per goal), started.jsonl (a marker per
goal, written by the shard before it starts the goal), baselines.jsonl (each goal's baselines,
written before its N loop and merged into its crash record if it crashes), warmup.jsonl and
header.json.

Crashes (§10.4): if a shard dies with a goal started and no result, that goal is recorded
as crash(shard, cause) and the shard is restarted with the remaining goals:
  cause "watchdog"  the driver killed it after the per-goal watchdog (300 s);
  cause "oom"       the slice's memory.events oom_kill counter rose;
  cause "signal N" / "exit N" otherwise (e.g. a manual kill);
  cause "unknown"   found on resume: a marker without a result from an earlier driver.
Resume: rerunning `run` skips every key that has a result line; a trailing partial line
(the shard was killed while writing) is removed first.

Stops (§10.5, full-run instructions), besides exit 3 and 4 from the shard:
  exit 7  the machine's memory outside the run slice fell below --min-free-mb (1024):
          MemAvailable minus what the slice may still take (cap - memory.current). The
          shard is killed and the unfinished goal's markers are removed, so a rerun runs it
          again (this is an external stop, not a property of the goal);
  exit 8  a crash cause other than oom or watchdog occurred a second time in OUTDIR.
  exit 13 a 9b-m stop rule (M9_PLAN 6.6), with SOLVE_BY_SAT_EVAL_M9BM=<expect.jsonl> (`m9bm-selftest` tests them).
  exit 14 a 9a-5 stop rule (M9_PLAN 6.7), with SOLVE_BY_SAT_EVAL_M9A5=<expect.jsonl> (`m9a5-selftest` tests them).
  exit 16 a 9c stop rule (M9_PLAN 6.8), with SOLVE_BY_SAT_EVAL_M9C=<expect.jsonl> (`m9c-selftest` tests them).
  exit 17 a 9c-2 stop rule (M9_PLAN 6.10), with SOLVE_BY_SAT_EVAL_M9C2=<expect.jsonl> (`m9c2-selftest` tests them).
  exit 18 a 9b-2 stop rule (M9_PLAN 6.12), with SOLVE_BY_SAT_EVAL_M9B2=<expect.jsonl> (`m9b2-selftest` tests them).
  exit 19 a 10c stop rule (M10_PLAN 4.1, 7.3), with SOLVE_BY_SAT_EVAL_M10=<expect.jsonl> (`m10-selftest` tests them).
9b-m: OUTDIR/peaks.jsonl gets the slice's memory.peak for each shard attempt (reset before it), with the keys started.
--after-shard CMD is run (through the shell, with OUTDIR as $1) after each completed shard
(the final status after a stop is written by the wrapper, Test/eval_full.sh); a failing
hook is logged and does not stop the run.
"""
import ctypes, fcntl, json, os, random, re, shutil, signal, subprocess, sys, time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
EXE = os.path.join(ROOT, ".lake/build/bin/eval_run")
CG = "/sys/fs/cgroup/user.slice/user-%d.slice/user@%d.service" % (os.getuid(), os.getuid())

# pre-registered (NOTES.md, milestone 7)
SEED_R1B, N_R1B = 70005, 300
SEED_PILOT_A, SEED_PILOT_B, PILOT_PER_TIER, PILOT_R1B = 70006, 70007, 50, 20
SHARD_SIZE, CAP_MB, WATCHDOG_S = 50, 2500, 300
PARALLEL_SHARDS = 1          # P of §10.5 decision 4 (owner's choice for the test machine)
MIN_FREE_MB = 1024           # stop condition: memory outside the evaluation slice


def reference_of(r):
    """8c-1/8d (M8_PLAN 4.4, 4.6): one reference record's answers, as `referenceOf` in
    Test/EvalRun.lean: the N where it was UNSAT (per-N rows; for a crash, and for a timeout without
    per-N rows, every N below last_N) and the N of its proof, if any."""
    rows = r.get("per_N") or []
    unsat = set()
    if r.get("outcome") == "crash" or (r.get("outcome") == "timeout" and not rows):
        unsat |= set(range(1, r.get("last_N") or 1))
    unsat |= {x["N"] for x in rows if x.get("result") == "unsat"}
    return unsat, (r.get("N") if r.get("outcome") == "proved" else None)


def load_reference(path):
    return {r["key"]: reference_of(r) for r in load(path)}


def crash_exactness(ref, last_n):
    """8d (M8_PLAN 4.6): the stop rules for a crash record written by the driver. The run passed
    every N below last_N without a proof, so it was UNSAT (or exited early) there."""
    if ref is None:
        return "the goal is not in the reference run"
    _, proved = ref
    if proved is not None and last_n is not None and proved < last_n:
        return f"passed N = {proved} without a proof (crash at N = {last_n}), where the reference run found a proof"
    return None


def exactness_selftest():
    """8d (M8_PLAN 4.6): the driver's crash-record check flags a crash past the reference's proof
    and nothing else; reference_of agrees with the Lean referenceOf on the hand-made records."""
    proved = reference_of({"outcome": "proved", "N": 3, "per_N": [{"N": 1, "result": "unsat"}, {"N": 3, "result": "proved"}]})
    crash = reference_of({"outcome": "crash", "cause": "oom", "last_N": 4})
    tmo = reference_of({"outcome": "timeout", "last_N": 3})
    cases = [("2 a crash at N = 5 past the reference's proof at N = 3", proved, 5, True),
             ("2 a crash at N = 4 past the reference's proof at N = 3", proved, 4, True),
             ("agree: a crash at the reference's proof N", proved, 3, False),
             ("agree: a crash below the reference's proof N", proved, 2, False),
             ("agree: a crash against a reference crash", crash, 9, False),
             ("agree: a crash with no N reached", proved, None, False),
             ("a goal missing from the reference", None, 2, True)]
    fails = 0
    for name, ref, n, want in cases:
        got = crash_exactness(ref, n)
        ok = bool(got) == want
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} {name}: {got or 'no stop'}")
    for name, got, want in [("reference of a crash", crash, ({1, 2, 3}, None)),
                            ("reference of a timeout without rows", tmo, ({1, 2}, None)),
                            ("reference of a proof", proved, ({1}, 3))]:
        ok = got == want
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} {name}: {got}")
    print(f"driver exactness (M8_PLAN 4.6): {len(cases) + 3 - fails} passed, {fails} failed")
    return 1 if fails else 0


M9A3_GROUPS_FRESH = ("rewrite_B", "rewrite_A", "control")
STOP_NAME = {10: "a 9a-3 stop rule, M9_PLAN 4.4", 11: "the 9a-4 stop rule, M9_PLAN 6.3",
             12: "a 9b stop rule, M9_PLAN 5.4", 13: "a 9b-m stop rule, M9_PLAN 6.6",
             14: "a 9a-5 stop rule, M9_PLAN 6.7", 16: "a 9c stop rule, M9_PLAN 6.8",
             17: "a 9c-2 stop rule, M9_PLAN 6.10", 18: "a 9b-2 stop rule, M9_PLAN 6.12",
             19: "a 10c stop rule, M10_PLAN 4.1"}
# every stop code m9a3_check can return (M9_PLAN 6.11, decision 3: 14, 16 and 17 had no name, so the driver raised a
# KeyError and exited 1 when printing the stop)
STOP_CODES = (10, 11, 12, 13, 14, 16, 17, 18, 19)


def stop_line(m9stop):
    """The line the driver prints for a milestone 9 stop (key, message, code)."""
    return f"STOP: {m9stop[1]} on {m9stop[0]} ({STOP_NAME[m9stop[2]]})"


def m9a3_stop(exp, r):
    """9a-3 (M9_PLAN 4.4, amendment 6.2 decision 6): the stop rules for one result record `r` against its line
    `exp` of eval/m9a3/expect.jsonl (None: the goal is not there).
    - A decoder failure (the shard also exits 3 on it).
    - A lost proof (`exp["lost_rule"]`: a group 1 goal whose 8c-1 proof used none of the probe's rules, or a group
      3 goal): no proof at or below the earlier N `Ne`, certified: UNSAT or the early exit at some N >= Ne, the N
      loop ending with no proof up to Nmax, a proof above Ne, or a crash record whose run passed Ne (last_N > Ne:
      every N below last_N was UNSAT or exited early). A run that hits a limit before Ne is not a stop.
    - Groups 2 and 3 (exactness): a proof that uses no generated rule (`rules_used`) and no `propext` path
      (`propext_used`) at an N where milestone 7's answer was UNSAT (`m7_unsat`)."""
    if exp is None:
        return "the goal is not in the 9a-3 expectations"
    out = r.get("outcome")
    if out in ("decoder_bug", "solver_error"):
        return f"a decoder failure (M9_PLAN 4.4): {out}: {str(r.get('reason', ''))[:200]}"
    if exp.get("lost_rule"):
        ne = exp["earlier_N"]
        why = None
        if out == "no_proof_le_Nmax":
            why = f"no proof up to N = {r.get('N')}"
        elif out == "proved" and r.get("N", 0) > ne:
            why = f"a proof only at N = {r['N']}"
        elif out == "crash" and (r.get("last_N") or 0) > ne:
            why = f"a crash at N = {r['last_N']}, after passing N = {ne}"
        else:
            for x in r.get("per_N") or []:
                if x.get("result") in ("unsat", "early_exit") and x.get("N", 0) >= ne:
                    why = f"{x['result']} at N = {x['N']}"
                    break
        if why:
            return f"a lost proof (M9_PLAN 4.4): {why}; the {exp['earlier']} proof is at N = {ne}"
    if exp.get("group") in M9A3_GROUPS_FRESH and out == "proved":
        n = r.get("N")
        if n in (exp.get("m7_unsat") or []) and not r.get("rules_used") and not r.get("propext_used"):
            return (f"exactness (M9_PLAN 4.4): a proof at N = {n} with no generated rule and no propext path, "
                    f"where milestone 7 was UNSAT")
    return None


def m9a3_selftest():
    """9a-3 (M9_PLAN 4.4): the driver's 9a-3 rule flags a hand-made case of each stop, and nothing else."""
    row = lambda n, res: {"N": n, "result": res}
    g1 = {"key": "k", "group": "g1_control", "earlier": "8c-1", "earlier_N": 3, "lost_rule": True}
    g1p = dict(g1, group="g1_rewrite_B", lost_rule=False)
    g3 = {"key": "k", "group": "control", "earlier": "m7", "earlier_N": 2, "lost_rule": True, "m7_unsat": [1]}
    g2 = {"key": "k", "group": "rewrite_B", "earlier": "m7", "earlier_N": None, "lost_rule": False,
          "m7_unsat": [1, 2, 3, 4]}
    proved = lambda n, **kw: dict({"outcome": "proved", "N": n, "per_N": [row(i, "unsat") for i in range(1, n)] +
                                   [row(n, "proved")], "rules_used": [], "propext_used": 0}, **kw)
    cases = [
        ("a decoder failure", g2, {"outcome": "decoder_bug", "reason": "kernel: type mismatch"}, True),
        ("lost: group 1, no proof up to Nmax", g1, {"outcome": "no_proof_le_Nmax", "N": 10,
                                                     "per_N": [row(i, "unsat") for i in range(1, 11)]}, True),
        ("lost: group 1, a proof above 8c-1's N", g1, proved(4), True),
        ("lost: group 1, UNSAT at 8c-1's N, then a timeout", g1,
         {"outcome": "timeout", "per_N": [row(1, "unsat"), row(2, "unsat"), row(3, "unsat"), row(4, "timeout")]}, True),
        ("lost: group 1, the early exit at 8c-1's N", g1, {"outcome": "timeout",
                                                           "per_N": [row(3, "early_exit"), row(4, "timeout")]}, True),
        ("lost: group 1, a crash after passing 8c-1's N", g1, {"outcome": "crash", "cause": "oom", "last_N": 4}, True),
        ("lost: group 3, no proof up to Nmax", g3, {"outcome": "no_proof_le_Nmax", "N": 10, "per_N": []}, True),
        ("exactness: group 2, a proof without rules where milestone 7 was UNSAT", g2, proved(3), True),
        ("exactness: group 3, a proof without rules where milestone 7 was UNSAT", g3, proved(1), True),
        ("not in the expectations", None, proved(1), True),
        ("agree: group 1, proved at 8c-1's N", g1, proved(3), False),
        ("agree: group 1, proved below 8c-1's N", g1, proved(2), False),
        ("agree: group 1, a timeout before 8c-1's N", g1, {"outcome": "timeout", "per_N": [row(1, "unsat"), row(2, "timeout")]}, False),
        ("agree: group 1, a crash at 8c-1's N", g1, {"outcome": "crash", "cause": "oom", "last_N": 3}, False),
        ("agree: group 1 with the probe's rules, no proof (listed, not a stop)", g1p,
         {"outcome": "no_proof_le_Nmax", "N": 10, "per_N": []}, False),
        ("agree: group 2, a proof with a generated rule where milestone 7 was UNSAT", g2,
         proved(3, rules_used=["rw.Eq.symm@ground#0"]), False),
        ("agree: group 2, a proof with a propext path where milestone 7 was UNSAT", g2, proved(2, propext_used=1), False),
        ("agree: group 2, a proof without rules above milestone 7's UNSAT N", g2, proved(5), False),
        ("agree: group 3, proved at milestone 7's N without rules", g3, proved(2), False)]
    fails = 0
    for name, exp, r, want in cases:
        got = m9a3_stop(exp, r)
        ok = bool(got) == want
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} {name}: {got or 'no stop'}")
    print(f"driver 9a-3 stop rules (M9_PLAN 4.4): {len(cases) - fails} passed, {fails} failed")
    return 1 if fails else 0


def m9a4_stop(exp, r):
    """9a-4 (M9_PLAN 6.3): the stop rule of the rerun for one result `r` against its line `exp` of
    eval/m9a4/expect.jsonl (9a-3's outcome `a3_outcome` and, if proved, `a3_N`; None: not there).
    - A decoder failure.
    - A goal that 9a-3 proved at N3 is proved at another N, or is not proved and the run did not end at a limit
      before an answer at N3. The answer at N3 counts as reached when some N >= N3 was UNSAT or exited early,
      the N loop ended with no proof up to Nmax, or a crash record passed N3 (last_N > N3). A timeout, memout or
      crash at an N <= N3 with no such answer is a limit, not a stop.
    A proof where 9a-3 ended at a limit is not a stop (the report lists it)."""
    if exp is None:
        return "the goal is not in the 9a-4 expectations"
    out = r.get("outcome")
    if out in ("decoder_bug", "solver_error"):
        return f"a decoder failure (M9_PLAN 6.3): {out}: {str(r.get('reason', ''))[:200]}"
    if exp.get("a3_outcome") != "proved":
        return None
    n3 = exp["a3_N"]
    if out == "proved":
        if r.get("N") != n3:
            return f"proved at N = {r.get('N')}, 9a-3 at N = {n3} (M9_PLAN 6.3)"
        return None
    why = None
    if out == "no_proof_le_Nmax":
        why = f"no proof up to N = {r.get('N')}"
    elif out == "crash" and (r.get("last_N") or 0) > n3:
        why = f"a crash at N = {r['last_N']}, after passing N = {n3}"
    else:
        for x in r.get("per_N") or []:
            if x.get("result") in ("unsat", "early_exit") and x.get("N", 0) >= n3:
                why = f"{x['result']} at N = {x['N']}"
                break
    return f"a lost proof (M9_PLAN 6.3): {why}; 9a-3 proved it at N = {n3}" if why else None


def m9a4_selftest():
    """9a-4 (M9_PLAN 6.3): the driver's 9a-4 rule flags a hand-made case of each stop, and nothing else."""
    row = lambda n, res: {"N": n, "result": res}
    e = {"key": "k", "a3_outcome": "proved", "a3_N": 3}
    lim = {"key": "k", "a3_outcome": "timeout", "a3_N": None}
    proved = lambda n: {"outcome": "proved", "N": n, "per_N": [row(i, "unsat") for i in range(1, n)] + [row(n, "proved")]}
    cases = [
        ("a decoder failure", e, {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("proved at a higher N", e, proved(4), True),
        ("proved at a lower N", e, proved(2), True),
        ("no proof up to Nmax", e, {"outcome": "no_proof_le_Nmax", "N": 10, "per_N": []}, True),
        ("UNSAT at 9a-3's N, then a timeout", e,
         {"outcome": "timeout", "per_N": [row(1, "unsat"), row(2, "unsat"), row(3, "unsat"), row(4, "timeout")]}, True),
        ("the early exit at 9a-3's N", e, {"outcome": "timeout", "per_N": [row(3, "early_exit"), row(4, "timeout")]}, True),
        ("a crash after passing 9a-3's N", e, {"outcome": "crash", "cause": "oom", "last_N": 4}, True),
        ("not in the expectations", None, proved(1), True),
        ("agree: proved at 9a-3's N", e, proved(3), False),
        ("agree: a timeout before 9a-3's N", e, {"outcome": "timeout", "per_N": [row(1, "unsat"), row(2, "timeout")]}, False),
        ("agree: a timeout at 9a-3's N", e, {"outcome": "timeout", "per_N": [row(2, "unsat"), row(3, "timeout")]}, False),
        ("agree: a memout at 9a-3's N", e, {"outcome": "crash", "cause": "oom", "last_N": 3}, False),
        ("agree: 9a-3 at a limit, now proved (reported)", lim, proved(5), False),
        ("agree: 9a-3 at a limit, now no proof", lim, {"outcome": "no_proof_le_Nmax", "N": 10}, False)]
    fails = 0
    for name, exp, r, want in cases:
        got = m9a4_stop(exp, r)
        ok = bool(got) == want
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} {name}: {got or 'no stop'}")
    print(f"driver 9a-4 stop rule (M9_PLAN 6.3): {len(cases) - fails} passed, {fails} failed")
    return 1 if fails else 0


def m9b_stop(exp, r):
    """9b (M9_PLAN 5.4): the stop rules for one result `r` against its line `exp` of eval/m9b/expect.jsonl (None:
    the goal is not there).
    - A decoder failure, in every group.
    - Group R: a goal that 9a-4 proved at N4, not proved at or below N4 although the run gave an answer at N4. The
      answer at N4 counts as reached when some N >= N4 was UNSAT or exited early, the N loop ended with no proof up
      to Nmax, or a crash record passed N4 (last_N > N4); a proof above N4 means N4 was UNSAT. A proof at or below
      N4 is not a stop (adding clauses cannot remove a proof, and may give a smaller one); a limit before an answer
      at N4 is not a stop.
    - Group F: a proof that uses no elimination clause (`elims_used`), no generated rule (`rules_used`) and no
      `propext` path (`propext_used`), at an N where milestone 7's answer was UNSAT (`m7_unsat`)."""
    if exp is None:
        return "the goal is not in the 9b expectations"
    out = r.get("outcome")
    if out in ("decoder_bug", "solver_error"):
        return f"a decoder failure (M9_PLAN 5.4): {out}: {str(r.get('reason', ''))[:200]}"
    g = exp.get("group", "")
    if g.startswith("R/") and exp.get("a4_outcome") == "proved":
        n4 = exp["a4_N"]
        if out == "proved":
            if r.get("N", 0) > n4:
                return f"a lost proof (M9_PLAN 5.4): proved only at N = {r['N']}; 9a-4 proved it at N = {n4}"
            return None
        why = None
        if out == "no_proof_le_Nmax":
            why = f"no proof up to N = {r.get('N')}"
        elif out == "crash" and (r.get("last_N") or 0) > n4:
            why = f"a crash at N = {r['last_N']}, after passing N = {n4}"
        else:
            for x in r.get("per_N") or []:
                if x.get("result") in ("unsat", "early_exit") and x.get("N", 0) >= n4:
                    why = f"{x['result']} at N = {x['N']}"
                    break
        return f"a lost proof (M9_PLAN 5.4): {why}; 9a-4 proved it at N = {n4}" if why else None
    if g.startswith("F_") and out == "proved":
        n = r.get("N")
        if n in (exp.get("m7_unsat") or []) and not r.get("elims_used") and not r.get("rules_used") \
                and not r.get("propext_used"):
            return (f"exactness (M9_PLAN 5.4): a proof at N = {n} with no elimination clause, generated rule or "
                    f"propext path, where milestone 7 was UNSAT")
    return None


def m9bm_answers(r):
    """9b-m: the answers a run record gave, {N: "yes" | "no"}: a proof is yes; UNSAT and the early exit are no; a
    crash record (no per_N) passed every N below its last_N, each no; a limit is no answer."""
    out = {}
    for x in r.get("per_N") or []:
        if x.get("result") == "proved":
            out[x["N"]] = "yes"
        elif x.get("result") in ("unsat", "early_exit"):
            out[x["N"]] = "no"
    if r.get("outcome") == "crash" and not r.get("per_N"):
        for n in range(1, r.get("last_N") or 0):
            out[n] = "no"
    if r.get("outcome") == "proved" and r.get("N") is not None:
        out[r["N"]] = "yes"
    return out


def m9bm_stop(exp, r):
    """9b-m (M9_PLAN 6.6): the stop rules for one result `r` against its line `exp` of the part's expect file (None: the
    goal is not there). `exp["ref"]` is the reference record (9b's, or for `lib` strict selection's: 9b's, or its
    memory rerun's where 9b crashed), `exp["mode"]` the part.
    - A decoder failure, in every part.
    - calib: where both answered an N, the answers differ; or both proved, at different N.
    - mem: a proof at an N where the reference's answer was no (UNSAT, the early exit, or passed by its crash).
    - lib: the reference proved at Ns, and the run gave no proof at or below Ns although it answered Ns (a no at some
      N >= Ns, or a proof above Ns). A limit before an answer at Ns is not a stop."""
    if exp is None:
        return "the goal is not in the 9b-m expectations"
    out = r.get("outcome")
    if out in ("decoder_bug", "solver_error"):
        return f"a decoder failure (M9_PLAN 6.6): {out}: {str(r.get('reason', ''))[:200]}"
    ref, mode = exp["ref"], exp["mode"]
    a, b = m9bm_answers(ref), m9bm_answers(r)
    if mode == "calib":
        for n in sorted(set(a) & set(b)):
            if a[n] != b[n]:
                return f"calibration (M9_PLAN 6.6): at N = {n} the answer is {b[n]}, 9b's {a[n]}"
        if out == "proved" and ref.get("outcome") == "proved" and r.get("N") != ref.get("N"):
            return f"calibration (M9_PLAN 6.6): proved at N = {r.get('N')}, 9b at N = {ref.get('N')}"
        return None
    if mode == "mem":
        if out == "proved" and a.get(r.get("N")) == "no":
            return f"memory rerun (M9_PLAN 6.6): a proof at N = {r['N']}, where 9b's answer was UNSAT"
        return None
    if mode == "lib":
        if ref.get("outcome") != "proved":
            return None
        ns = ref["N"]
        if out == "proved" and r.get("N", 0) <= ns:
            return None
        why = None
        if out == "proved":
            why = f"proved only at N = {r['N']}"
        else:
            for n in sorted(b):
                if b[n] == "no" and n >= ns:
                    why = f"no at N = {n}"
                    break
            if why is None and out == "no_proof_le_Nmax":
                why = f"no proof up to N = {r.get('N')}"
        return f"a lost proof (M9_PLAN 6.6): {why}; strict selection proved it at N = {ns}" if why else None
    return f"unknown 9b-m mode {mode!r}"


def m9bm_selftest():
    """9b-m (M9_PLAN 6.6): the driver's 9b-m rules flag a hand-made case of each stop, and nothing else."""
    row = lambda n, res: {"N": n, "result": res}
    proved = lambda n: {"outcome": "proved", "N": n, "per_N": [row(i, "unsat") for i in range(1, n)] + [row(n, "proved")]}
    nop = {"outcome": "no_proof_le_Nmax", "N": 10, "per_N": [row(i, "unsat") for i in range(1, 11)]}
    tmo = lambda n: {"outcome": "timeout", "per_N": [row(i, "unsat") for i in range(1, n)] + [row(n, "timeout")]}
    crash = lambda n: {"outcome": "crash", "cause": "oom", "last_N": n}
    E = lambda mode, ref: {"key": "k", "mode": mode, "ref": ref}
    cases = [
        ("a decoder failure (calib)", E("calib", proved(3)), {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a decoder failure (mem)", E("mem", crash(4)), {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a decoder failure (lib)", E("lib", nop), {"outcome": "solver_error", "reason": "x"}, True),
        ("calib: proved where 9b was UNSAT", E("calib", nop), proved(4), True),
        ("calib: UNSAT where 9b proved", E("calib", proved(4)), nop, True),
        ("calib: the early exit where 9b proved", E("calib", proved(4)),
         {"outcome": "timeout", "per_N": [row(4, "early_exit"), row(5, "timeout")]}, True),
        ("calib: a crash passing 9b's proof", E("calib", proved(4)), crash(6), True),
        ("mem: a proof where 9b was UNSAT (passed by its crash)", E("mem", crash(6)), proved(3), True),
        ("lib: proved above strict's N", E("lib", proved(3)), proved(4), True),
        ("lib: no proof up to Nmax", E("lib", proved(3)), nop, True),
        ("lib: UNSAT at strict's N, then a timeout", E("lib", proved(3)), tmo(4), True),
        ("lib: a crash after passing strict's N", E("lib", proved(3)), crash(5), True),
        ("not in the expectations", None, proved(1), True),
        ("agree: calib same proof", E("calib", proved(4)), proved(4), False),
        ("agree: calib a timeout before 9b's proof", E("calib", proved(4)), tmo(3), False),
        ("agree: calib 9b at a limit, now proved", E("calib", tmo(5)), proved(6), False),
        ("agree: calib 9b crashed, now no proof", E("calib", crash(5)), nop, False),
        ("agree: mem a proof at 9b's crash N", E("mem", crash(6)), proved(6), False),
        ("agree: mem no proof", E("mem", crash(6)), nop, False),
        ("agree: mem a crash again", E("mem", crash(6)), crash(8), False),
        ("agree: lib proved at strict's N", E("lib", proved(3)), proved(3), False),
        ("agree: lib proved below strict's N", E("lib", proved(3)), proved(2), False),
        ("agree: lib a timeout at strict's N", E("lib", proved(3)), tmo(3), False),
        ("agree: lib a crash at strict's N", E("lib", proved(3)), crash(3), False),
        ("agree: lib strict had no proof", E("lib", nop), nop, False)]
    fails = 0
    for name, exp, r, want in cases:
        got = m9bm_stop(exp, r)
        ok = bool(got) == want
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} {name}: {got or 'no stop'}")
    print(f"driver 9b-m stop rules (M9_PLAN 6.6): {len(cases) - fails} passed, {fails} failed")
    return 1 if fails else 0


def m9a5_stop(exp, r):
    """9a-5 (M9_PLAN 6.7, step 4): the stop rules for one result `r` against its line `exp` of the part's expect file
    (None: the goal is not there). `exp["mode"]` is `strict` (the same-machine baseline) or `mid` (the chosen version
    of the middle variant), `exp["ref"]` for `mid` the same-machine strict record of the same spec.
    - Every mode: a decoder failure; an internal error (a compile error whose reason is `solve_by_sat: internal`).
    - mid: at an N both answered, strict yes and the middle variant no; or strict proved at Ns and the run answered Ns
      or above without a proof at or below Ns (a no at some N >= Ns, a proof above Ns, no proof up to Nmax). A limit
      before an answer at Ns is not a stop."""
    if exp is None:
        return "the goal is not in the 9a-5 expectations"
    out = r.get("outcome")
    if out in ("decoder_bug", "solver_error"):
        return f"a decoder failure (M9_PLAN 6.7): {out}: {str(r.get('reason', ''))[:200]}"
    if "solve_by_sat: internal" in str(r.get("reason", "")):
        return f"an internal error (M9_PLAN 6.7): {str(r.get('reason', ''))[:200]}"
    if exp["mode"] == "strict":
        return None
    if exp["mode"] != "mid":
        return f"unknown 9a-5 mode {exp['mode']!r}"
    ref = exp.get("ref")
    if ref is None:
        return "no same-machine strict result for the goal"
    a, b = m9bm_answers(ref), m9bm_answers(r)
    for n in sorted(set(a) & set(b)):
        if a[n] == "yes" and b[n] == "no":
            return f"a lost proof (M9_PLAN 6.7): strict selection proved at N = {n}, the middle variant UNSAT there"
    m = m9bm_stop({"key": exp["key"], "mode": "lib", "ref": ref}, r)
    return m.replace("6.6", "6.7") if m else None


def m9a5_selftest():
    """9a-5 (M9_PLAN 6.7): the driver's 9a-5 rules flag a hand-made case of each stop, and nothing else."""
    row = lambda n, res: {"N": n, "result": res}
    proved = lambda n: {"outcome": "proved", "N": n, "per_N": [row(i, "unsat") for i in range(1, n)] + [row(n, "proved")]}
    nop = {"outcome": "no_proof_le_Nmax", "N": 10, "per_N": [row(i, "unsat") for i in range(1, 11)]}
    tmo = lambda n: {"outcome": "timeout", "per_N": [row(i, "unsat") for i in range(1, n)] + [row(n, "timeout")]}
    crash = lambda n: {"outcome": "crash", "cause": "oom", "last_N": n}
    ie = {"outcome": "compile_error", "reason": "solve_by_sat: internal: the compiled rule rw.f.congr.1@H#3 is …"}
    E = lambda mode, ref: {"key": "k", "mode": mode, "ref": ref}
    cases = [
        ("a decoder failure (strict)", E("strict", None), {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a decoder failure (mid)", E("mid", nop), {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a solver error (mid)", E("mid", nop), {"outcome": "solver_error", "reason": "x"}, True),
        ("an internal error (strict)", E("strict", None), ie, True),
        ("an internal error (mid)", E("mid", nop), ie, True),
        ("mid: UNSAT where strict proved", E("mid", proved(4)), nop, True),
        ("mid: proved above strict's N", E("mid", proved(3)), proved(4), True),
        ("mid: UNSAT at strict's N, then a timeout", E("mid", proved(3)), tmo(4), True),
        ("mid: a crash after passing strict's N", E("mid", proved(3)), crash(5), True),
        ("mid: no strict result", E("mid", None), proved(3), True),
        ("not in the expectations", None, proved(1), True),
        ("agree: strict anything", E("strict", None), nop, False),
        ("agree: strict a plain compile error", E("strict", None), {"outcome": "compile_error", "reason": "unsupported"}, False),
        ("agree: mid proved at strict's N", E("mid", proved(3)), proved(3), False),
        ("agree: mid proved below strict's N", E("mid", proved(3)), proved(2), False),
        ("agree: mid proved where strict had none", E("mid", nop), proved(6), False),
        ("agree: mid a timeout before strict's N", E("mid", proved(5)), tmo(4), False),
        ("agree: mid a timeout at strict's N", E("mid", proved(3)), tmo(3), False),
        ("agree: mid a crash at strict's N", E("mid", proved(3)), crash(3), False),
        ("agree: mid strict at a limit, mid UNSAT", E("mid", tmo(5)), nop, False)]
    fails = 0
    for name, exp, r, want in cases:
        got = m9a5_stop(exp, r)
        ok = bool(got) == want
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} {name}: {got or 'no stop'}")
    print(f"driver 9a-5 stop rules (M9_PLAN 6.7): {len(cases) - fails} passed, {fails} failed")
    return 1 if fails else 0


def m9c_stop(exp, r):
    """9c (M9_PLAN 6.8, "Stop rules"): the stop rules for one result `r` against its line `exp` of the part's expect
    file (None: the goal is not there). `exp["mode"]`:
    - every mode: a decoder failure; an internal error (a reason containing `solve_by_sat: internal`);
    - `plain` (group B2): nothing more;
    - `regr` (groups B and R, `exp["ref"]` the same spec's record in 9a-5's strict_B or strict_R): at an N both
      answered, 9a-5 SAT and 9c UNSAT; 9a-5 proved at Ns and the run answered Ns or above without a proof at or below
      Ns (9a-5's mid rule, `m9a5_stop`);
    - `f2` (group F2, `exp["m7_unsat"]` milestone 7's UNSAT Ns): a proof that uses no elimination clause (`elims_used`),
      no induction rule (`induct_used`), no generated rule (`rules_used`) and no `propext` path (`propext_used`), at an
      N where milestone 7's answer was UNSAT."""
    if exp is None:
        return "the goal is not in the 9c expectations"
    out = r.get("outcome")
    if out in ("decoder_bug", "solver_error"):
        return f"a decoder failure (M9_PLAN 6.8): {out}: {str(r.get('reason', ''))[:200]}"
    if "solve_by_sat: internal" in str(r.get("reason", "")):
        return f"an internal error (M9_PLAN 6.8): {str(r.get('reason', ''))[:200]}"
    mode = exp.get("mode")
    if mode == "plain":
        return None
    if mode == "regr":
        m = m9a5_stop({"key": exp["key"], "mode": "mid", "ref": exp.get("ref")}, r)
        if m and exp.get("ref") is None:
            return "no 9a-5 strict result for the goal"
        return m.replace("6.7", "6.8").replace("strict selection", "9a-5").replace("the middle variant", "9c") \
            if m else None
    if mode == "f2":
        n = r.get("N")
        if out == "proved" and n in (exp.get("m7_unsat") or []) and not r.get("elims_used") \
                and not r.get("induct_used") and not r.get("rules_used") and not r.get("propext_used"):
            return (f"exactness (M9_PLAN 6.8): a proof at N = {n} with no elimination clause, induction rule, "
                    f"generated rule or propext path, where milestone 7 was UNSAT")
        return None
    return f"unknown 9c mode {mode!r}"


def m9c_selftest():
    """9c (M9_PLAN 6.8): the driver's 9c rules flag a hand-made case of each stop, and nothing else."""
    row = lambda n, res: {"N": n, "result": res}
    proved = lambda n, **kw: dict({"outcome": "proved", "N": n, "per_N": [row(i, "unsat") for i in range(1, n)] +
                                   [row(n, "proved")]}, **kw)
    nop = {"outcome": "no_proof_le_Nmax", "N": 10, "per_N": [row(i, "unsat") for i in range(1, 11)]}
    tmo = lambda n: {"outcome": "timeout", "per_N": [row(i, "unsat") for i in range(1, n)] + [row(n, "timeout")]}
    crash = lambda n: {"outcome": "crash", "cause": "oom", "last_N": n}
    ie = {"outcome": "compile_error", "reason": "solve_by_sat: internal: the motive check failed for Nat.recAux.n"}
    P = {"key": "k", "mode": "plain"}
    G = lambda ref: {"key": "k", "mode": "regr", "ref": ref}
    F = {"key": "k", "mode": "f2", "m7_unsat": [1, 2, 3, 4]}
    cases = [
        ("a decoder failure (B2)", P, {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a decoder failure (R)", G(nop), {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a solver error (F2)", F, {"outcome": "solver_error", "reason": "x"}, True),
        ("an internal error (B2)", P, ie, True),
        ("an internal error (R)", G(nop), ie, True),
        ("an internal error (F2)", F, ie, True),
        ("regr: UNSAT where 9a-5 proved", G(proved(4)), nop, True),
        ("regr: proved above 9a-5's N", G(proved(3)), proved(4), True),
        ("regr: UNSAT at 9a-5's N, then a timeout", G(proved(3)), tmo(4), True),
        ("regr: a crash after passing 9a-5's N", G(proved(3)), crash(5), True),
        ("regr: no 9a-5 result", G(None), proved(3), True),
        ("F2: a proof with nothing new at an UNSAT N", F, proved(3), True),
        ("F2: the same, empty fields", F, proved(3, elims_used={}, induct_used=[], rules_used=[], propext_used=0), True),
        ("not in the expectations", None, proved(1), True),
        ("unknown mode", {"key": "k", "mode": "x"}, proved(1), True),
        ("agree: B2 anything", P, nop, False),
        ("agree: B2 a plain compile error", P, {"outcome": "compile_error", "reason": "unsupported"}, False),
        ("agree: regr proved at 9a-5's N", G(proved(3)), proved(3), False),
        ("agree: regr proved below 9a-5's N", G(proved(3)), proved(2), False),
        ("agree: regr proved where 9a-5 had none", G(nop), proved(6), False),
        ("agree: regr a timeout before 9a-5's N", G(proved(5)), tmo(4), False),
        ("agree: regr a crash at 9a-5's N", G(proved(3)), crash(3), False),
        ("agree: F2 an induction rule at an UNSAT N", F, proved(3, induct_used=["Nat.recAux.n"]), False),
        ("agree: F2 an elimination clause at an UNSAT N", F, proved(3, elims_used={"or": 1}), False),
        ("agree: F2 a generated rule at an UNSAT N", F, proved(3, rules_used=["rw.Eq.symm@H#1"]), False),
        ("agree: F2 a propext path at an UNSAT N", F, proved(3, propext_used=1), False),
        ("agree: F2 nothing new above milestone 7's UNSAT Ns", F, proved(5), False),
        ("agree: F2 no proof", F, nop, False)]
    fails = 0
    for name, exp, r, want in cases:
        got = m9c_stop(exp, r)
        ok = bool(got) == want
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} {name}: {got or 'no stop'}")
    print(f"driver 9c stop rules (M9_PLAN 6.8): {len(cases) - fails} passed, {fails} failed")
    return 1 if fails else 0


def m9c2_stop(exp, r):
    """9c-2 (M9_PLAN 6.10, "Stop rules"): the stop rules for one result `r` against its line `exp` of the part's expect
    file (None: the goal is not there). `exp["mode"]`:
    - every mode: a decoder failure; an internal error (a reason containing `solve_by_sat: internal`);
    - `plain` (group B3): nothing more;
    - `regr` (groups B2 and R, `exp["ref"]` the same spec's record in 9c's run): at an N that both runs answered, 9c's
      answer SAT and 9c-2's UNSAT (`m9bm_answers`: a proof is SAT; UNSAT and the early exit are UNSAT);
    - `f2` (group F2): 9c's rule (`m9c_stop`, mode `f2`)."""
    if exp is None:
        return "the goal is not in the 9c-2 expectations"
    out = r.get("outcome")
    if out in ("decoder_bug", "solver_error"):
        return f"a decoder failure (M9_PLAN 6.10): {out}: {str(r.get('reason', ''))[:200]}"
    if "solve_by_sat: internal" in str(r.get("reason", "")):
        return f"an internal error (M9_PLAN 6.10): {str(r.get('reason', ''))[:200]}"
    mode = exp.get("mode")
    if mode == "plain":
        return None
    if mode == "regr":
        ref = exp.get("ref")
        if ref is None:
            return "no 9c result for the goal"
        a, b = m9bm_answers(ref), m9bm_answers(r)
        for n in sorted(set(a) & set(b)):
            if a[n] == "yes" and b[n] == "no":
                return f"a lost proof (M9_PLAN 6.10): 9c proved at N = {n}, 9c-2 UNSAT there"
        return None
    if mode == "f2":
        m = m9c_stop(dict(exp, mode="f2"), r)
        return m.replace("6.8", "6.10") if m else None
    return f"unknown 9c-2 mode {mode!r}"


def m9c2_selftest():
    """9c-2 (M9_PLAN 6.10): the driver's 9c-2 rules flag a hand-made case of each stop, and nothing else."""
    row = lambda n, res: {"N": n, "result": res}
    proved = lambda n, **kw: dict({"outcome": "proved", "N": n, "per_N": [row(i, "unsat") for i in range(1, n)] +
                                   [row(n, "proved")]}, **kw)
    nop = {"outcome": "no_proof_le_Nmax", "N": 10, "per_N": [row(i, "unsat") for i in range(1, 11)]}
    tmo = lambda n: {"outcome": "timeout", "per_N": [row(i, "unsat") for i in range(1, n)] + [row(n, "timeout")]}
    crash = lambda n: {"outcome": "crash", "cause": "oom", "last_N": n}
    early = lambda n: {"outcome": "no_proof_le_Nmax", "N": 10,
                       "per_N": [row(i, "early_exit") for i in range(1, n + 1)] + [row(i, "unsat") for i in range(n + 1, 11)]}
    ie = {"outcome": "compile_error", "reason": "solve_by_sat: internal: the motive check failed for Nat.strongRecOn.n"}
    P = {"key": "k", "mode": "plain"}
    G = lambda ref: {"key": "k", "mode": "regr", "ref": ref}
    F = {"key": "k", "mode": "f2", "m7_unsat": [1, 2, 3, 4]}
    cases = [
        ("a decoder failure (B3)", P, {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a decoder failure (R)", G(nop), {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a solver error (F2)", F, {"outcome": "solver_error", "reason": "x"}, True),
        ("an internal error (B3)", P, ie, True),
        ("an internal error (B2)", G(nop), ie, True),
        ("an internal error (F2)", F, ie, True),
        ("regr: UNSAT where 9c proved", G(proved(4)), nop, True),
        ("regr: UNSAT at 9c's N, then a timeout", G(proved(3)), tmo(4), True),
        ("regr: a crash after passing 9c's N", G(proved(3)), crash(5), True),
        ("regr: the early exit where 9c proved", G(proved(2)), early(2), True),
        ("regr: proved above 9c's N (UNSAT at it)", G(proved(3)), proved(4), True),
        ("regr: no 9c result", G(None), proved(3), True),
        ("F2: a proof with nothing new at an UNSAT N", F, proved(3), True),
        ("F2: the same, empty fields", F, proved(3, elims_used={}, induct_used=[], rules_used=[], propext_used=0), True),
        ("not in the expectations", None, proved(1), True),
        ("unknown mode", {"key": "k", "mode": "x"}, proved(1), True),
        ("agree: B3 anything", P, nop, False),
        ("agree: B3 a plain compile error", P, {"outcome": "compile_error", "reason": "unsupported"}, False),
        ("agree: regr proved at 9c's N", G(proved(3)), proved(3), False),
        ("agree: regr proved below 9c's N", G(proved(3)), proved(2), False),
        ("agree: regr proved where 9c had none", G(nop), proved(6), False),
        ("agree: regr a timeout before 9c's N", G(proved(5)), tmo(4), False),
        ("agree: regr a timeout at 9c's N", G(proved(4)), tmo(4), False),
        ("agree: regr a crash at 9c's N", G(proved(3)), crash(3), False),
        ("agree: regr UNSAT where 9c timed out", G(tmo(4)), nop, False),
        ("agree: F2 an induction rule at an UNSAT N", F, proved(3, induct_used=["Nat.strongRecOn.n"]), False),
        ("agree: F2 an elimination clause at an UNSAT N", F, proved(3, elims_used={"or": 1}), False),
        ("agree: F2 a generated rule at an UNSAT N", F, proved(3, rules_used=["rw.Eq.symm@H#1"]), False),
        ("agree: F2 a propext path at an UNSAT N", F, proved(3, propext_used=1), False),
        ("agree: F2 nothing new above milestone 7's UNSAT Ns", F, proved(5), False),
        ("agree: F2 no proof", F, nop, False)]
    fails = 0
    for name, exp, r, want in cases:
        got = m9c2_stop(exp, r)
        ok = bool(got) == want
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} {name}: {got or 'no stop'}")
    # 6.11, decision 3: the driver prints a stop of 17 (and of every other code) without failing
    for code in STOP_CODES:
        try:
            line = stop_line(("k", "a stop", code))
            ok = line.startswith("STOP: a stop on k (") and line.endswith(")")
        except KeyError:
            line, ok = "KeyError", False
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} the driver prints a stop of {code}: {line}")
    print(f"driver 9c-2 stop rules (M9_PLAN 6.10): {len(cases) + len(STOP_CODES) - fails} passed, {fails} failed")
    return 1 if fails else 0


def m9b2_stop(exp, r):
    """9b-2 (M9_PLAN 6.12, "Stop rules"): the stop rules for one result `r` against its line `exp` of the part's expect
    file (None: the goal is not there). `exp["mode"]`:
    - every mode: a decoder failure; an internal error (a reason containing `solve_by_sat: internal`);
    - `plain` (group B4): nothing more;
    - `regr` (groups B and R, `exp["ref"]` the same spec's record in 9a-5's strict_B or strict_R): at an N that both
      runs answered, the baseline's answer SAT and 9b-2's UNSAT (`m9bm_answers`: a proof is SAT; UNSAT and the early
      exit are UNSAT);
    - `f3` (group F3, `exp["m7_unsat"]` milestone 7's UNSAT Ns; F3 is empty, the rule is kept as pre-registered): a
      proof that uses no elimination clause (`elims_used`), contradiction rule (`contra_used`), excluded-middle clause
      (`em_used`), induction rule (`induct_used`), generated rule (`rules_used`) or `propext` path (`propext_used`), at
      an N where milestone 7's answer was UNSAT."""
    if exp is None:
        return "the goal is not in the 9b-2 expectations"
    out = r.get("outcome")
    if out in ("decoder_bug", "solver_error"):
        return f"a decoder failure (M9_PLAN 6.12): {out}: {str(r.get('reason', ''))[:200]}"
    if "solve_by_sat: internal" in str(r.get("reason", "")):
        return f"an internal error (M9_PLAN 6.12): {str(r.get('reason', ''))[:200]}"
    mode = exp.get("mode")
    if mode == "plain":
        return None
    if mode == "regr":
        ref = exp.get("ref")
        if ref is None:
            return "no 9a-5 strict result for the goal"
        a, b = m9bm_answers(ref), m9bm_answers(r)
        for n in sorted(set(a) & set(b)):
            if a[n] == "yes" and b[n] == "no":
                return f"a lost proof (M9_PLAN 6.12): 9a-5 proved at N = {n}, 9b-2 UNSAT there"
        return None
    if mode == "f3":
        n = r.get("N")
        if out == "proved" and n in (exp.get("m7_unsat") or []) and not r.get("elims_used") \
                and not r.get("contra_used") and not r.get("em_used") and not r.get("induct_used") \
                and not r.get("rules_used") and not r.get("propext_used"):
            return (f"exactness (M9_PLAN 6.12): a proof at N = {n} with no elimination clause, contradiction rule, "
                    f"excluded-middle clause, induction rule, generated rule or propext path, where milestone 7 was UNSAT")
        return None
    return f"unknown 9b-2 mode {mode!r}"


def m9b2_selftest():
    """9b-2 (M9_PLAN 6.12): the driver's 9b-2 rules flag a hand-made case of each stop, and nothing else; and the driver
    prints a stop of every code."""
    row = lambda n, res: {"N": n, "result": res}
    proved = lambda n, **kw: dict({"outcome": "proved", "N": n, "per_N": [row(i, "unsat") for i in range(1, n)] +
                                   [row(n, "proved")]}, **kw)
    nop = {"outcome": "no_proof_le_Nmax", "N": 10, "per_N": [row(i, "unsat") for i in range(1, 11)]}
    tmo = lambda n: {"outcome": "timeout", "per_N": [row(i, "unsat") for i in range(1, n)] + [row(n, "timeout")]}
    crash = lambda n: {"outcome": "crash", "cause": "oom", "last_N": n}
    early = lambda n: {"outcome": "no_proof_le_Nmax", "N": 10,
                       "per_N": [row(i, "early_exit") for i in range(1, n + 1)] + [row(i, "unsat") for i in range(n + 1, 11)]}
    ie = {"outcome": "compile_error", "reason": "solve_by_sat: internal: the excluded-middle clause of c:P has the case "
                                               "hypothesis c:Q"}
    P = {"key": "k", "mode": "plain"}
    G = lambda ref: {"key": "k", "mode": "regr", "ref": ref}
    F = {"key": "k", "mode": "f3", "m7_unsat": [1, 2, 3, 4]}
    cases = [
        ("a decoder failure (B4)", P, {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a decoder failure (R)", G(nop), {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a solver error (F3)", F, {"outcome": "solver_error", "reason": "x"}, True),
        ("an internal error (B4)", P, ie, True),
        ("an internal error (B)", G(nop), ie, True),
        ("an internal error (F3)", F, ie, True),
        ("regr: UNSAT where 9a-5 proved", G(proved(4)), nop, True),
        ("regr: UNSAT at 9a-5's N, then a timeout", G(proved(3)), tmo(4), True),
        ("regr: a crash after passing 9a-5's N", G(proved(3)), crash(5), True),
        ("regr: the early exit where 9a-5 proved", G(proved(2)), early(2), True),
        ("regr: proved above 9a-5's N (UNSAT at it)", G(proved(3)), proved(4), True),
        ("regr: no 9a-5 result", G(None), proved(3), True),
        ("F3: a proof with nothing new at an UNSAT N", F, proved(3), True),
        ("F3: the same, empty fields", F, proved(3, elims_used={}, contra_used=0, em_used=0, induct_used=[],
                                                 rules_used=[], propext_used=0), True),
        ("not in the expectations", None, proved(1), True),
        ("unknown mode", {"key": "k", "mode": "x"}, proved(1), True),
        ("agree: B4 anything", P, nop, False),
        ("agree: B4 a plain compile error", P, {"outcome": "compile_error", "reason": "unsupported"}, False),
        ("agree: regr proved at 9a-5's N", G(proved(3)), proved(3), False),
        ("agree: regr proved below 9a-5's N", G(proved(3)), proved(2), False),
        ("agree: regr proved where 9a-5 had none", G(nop), proved(6), False),
        ("agree: regr a timeout before 9a-5's N", G(proved(5)), tmo(4), False),
        ("agree: regr a timeout at 9a-5's N", G(proved(4)), tmo(4), False),
        ("agree: regr a crash at 9a-5's N", G(proved(3)), crash(3), False),
        ("agree: regr UNSAT where 9a-5 timed out", G(tmo(4)), nop, False),
        ("agree: F3 a contradiction rule at an UNSAT N", F, proved(3, contra_used=1), False),
        ("agree: F3 an excluded-middle split at an UNSAT N", F, proved(3, em_used=1), False),
        ("agree: F3 an elimination clause at an UNSAT N", F, proved(3, elims_used={"or": 1}), False),
        ("agree: F3 an induction rule at an UNSAT N", F, proved(3, induct_used=["Nat.recAux.n"]), False),
        ("agree: F3 a generated rule at an UNSAT N", F, proved(3, rules_used=["rw.Eq.symm@H#1"]), False),
        ("agree: F3 a propext path at an UNSAT N", F, proved(3, propext_used=1), False),
        ("agree: F3 nothing new above milestone 7's UNSAT Ns", F, proved(5), False),
        ("agree: F3 no proof", F, nop, False)]
    fails = 0
    for name, exp, r, want in cases:
        got = m9b2_stop(exp, r)
        ok = bool(got) == want
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} {name}: {got or 'no stop'}")
    for code in STOP_CODES:
        try:
            line = stop_line(("k", "a stop", code))
            ok = line.startswith("STOP: a stop on k (") and line.endswith(")")
        except KeyError:
            line, ok = "KeyError", False
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} the driver prints a stop of {code}: {line}")
    print(f"driver 9b-2 stop rules (M9_PLAN 6.12): {len(cases) + len(STOP_CODES) - fails} passed, {fails} failed")
    return 1 if fails else 0


def m10_stop(exp, r):
    """10c (M10_PLAN 4.1, amendment 7.3): the stop rules for one result `r` against its line `exp` of the part's expect
    file (None: the goal is not there). `exp["mode"]`:
    - every mode: a decoder failure; an internal error (a reason containing `solve_by_sat: internal`);
    - `plain` (the setting "off", groups L1 and L2): nothing more;
    - `regr` ("defaults" against the same goal's "off" record, the second phase of "bang" against its "defaults"
      record, `exp["ref"]`): at an N that both runs answered, the reference SAT and this run UNSAT (`m9bm_answers`:
      a proof is SAT; UNSAT and the early exit are UNSAT; a crash passed every N below its last N). Adding clauses
      cannot remove a proof;
    - `same` (the consistency check, `exp["ref"]` the same spec's record in 9a-5's strict_B on the other machine): at
      an N that both runs answered, different answers."""
    if exp is None:
        return "the goal is not in the 10c expectations"
    out = r.get("outcome")
    if out in ("decoder_bug", "solver_error"):
        return f"a decoder failure (M10_PLAN 4.1): {out}: {str(r.get('reason', ''))[:200]}"
    if "solve_by_sat: internal" in str(r.get("reason", "")):
        return f"an internal error (M10_PLAN 4.1): {str(r.get('reason', ''))[:200]}"
    mode = exp.get("mode")
    if mode == "plain":
        return None
    if mode in ("regr", "same"):
        ref = exp.get("ref")
        if ref is None:
            return "no reference record for the goal"
        a, b = m9bm_answers(ref), m9bm_answers(r)
        for n in sorted(set(a) & set(b)):
            if a[n] == "yes" and b[n] == "no":
                return f"a lost proof (M10_PLAN 4.1): the reference proved at N = {n}, this run UNSAT there"
            if mode == "same" and a[n] != b[n]:
                return f"a disagreement (M10_PLAN 4.1): at N = {n} the reference answered {a[n]}, this run {b[n]}"
        return None
    return f"unknown 10c mode {mode!r}"


def m10_selftest():
    """10c (M10_PLAN 4.1): the driver's 10c rules flag a hand-made case of each stop, and nothing else; and the driver
    prints a stop of every code."""
    row = lambda n, res: {"N": n, "result": res}
    proved = lambda n: {"outcome": "proved", "N": n, "per_N": [row(i, "unsat") for i in range(1, n)] + [row(n, "proved")]}
    nop = {"outcome": "no_proof_le_Nmax", "N": 10, "per_N": [row(i, "unsat") for i in range(1, 11)]}
    tmo = lambda n: {"outcome": "timeout", "per_N": [row(i, "unsat") for i in range(1, n)] + [row(n, "timeout")]}
    crash = lambda n: {"outcome": "crash", "cause": "oom", "last_N": n}
    early = lambda n: {"outcome": "no_proof_le_Nmax", "N": 10,
                       "per_N": [row(i, "early_exit") for i in range(1, n + 1)] + [row(i, "unsat") for i in range(n + 1, 11)]}
    ie = {"outcome": "compile_error", "reason": "solve_by_sat: internal: a rule's shape"}
    P = {"key": "k", "mode": "plain"}
    G = lambda ref: {"key": "k", "mode": "regr", "ref": ref}
    S = lambda ref: {"key": "k", "mode": "same", "ref": ref}
    cases = [
        ("a decoder failure (off)", P, {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a decoder failure (defaults)", G(nop), {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a solver error (check)", S(nop), {"outcome": "solver_error", "reason": "x"}, True),
        ("an internal error (off)", P, ie, True),
        ("an internal error (bang)", G(nop), ie, True),
        ("an internal error (check)", S(nop), ie, True),
        ("regr: UNSAT where off proved", G(proved(4)), nop, True),
        ("regr: UNSAT at the reference's N, then a timeout", G(proved(3)), tmo(4), True),
        ("regr: a crash after passing the reference's N", G(proved(3)), crash(5), True),
        ("regr: the early exit where the reference proved", G(proved(2)), early(2), True),
        ("regr: proved above the reference's N (UNSAT at it)", G(proved(3)), proved(4), True),
        ("regr: no reference record", G(None), proved(3), True),
        ("same: UNSAT where the other machine proved", S(proved(4)), nop, True),
        ("same: proved where the other machine was UNSAT", S(nop), proved(6), True),
        ("same: no reference record", S(None), proved(3), True),
        ("not in the expectations", None, proved(1), True),
        ("unknown mode", {"key": "k", "mode": "x"}, proved(1), True),
        ("agree: plain anything", P, nop, False),
        ("agree: plain a compile error", P, {"outcome": "compile_error", "reason": "unsupported"}, False),
        ("agree: regr proved at the reference's N", G(proved(3)), proved(3), False),
        ("agree: regr proved below the reference's N", G(proved(3)), proved(2), False),
        ("agree: regr proved where the reference had none", G(nop), proved(6), False),
        ("agree: regr a timeout before the reference's N", G(proved(5)), tmo(4), False),
        ("agree: regr a crash at the reference's N", G(proved(3)), crash(3), False),
        ("agree: same proved at the same N", S(proved(3)), proved(3), False),
        ("agree: same a timeout where the other proved", S(proved(5)), tmo(5), False),
        ("agree: same proved where the other timed out", S(tmo(4)), proved(4), False),
        ("agree: same UNSAT throughout", S(nop), nop, False)]
    fails = 0
    for name, exp, r, want in cases:
        got = m10_stop(exp, r)
        ok = bool(got) == want
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} {name}: {got or 'no stop'}")
    for code in STOP_CODES:
        try:
            line = stop_line(("k", "a stop", code))
            ok = line.startswith("STOP: a stop on k (") and line.endswith(")")
        except KeyError:
            line, ok = "KeyError", False
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} the driver prints a stop of {code}: {line}")
    print(f"driver 10c stop rules (M10_PLAN 4.1): {len(cases) + len(STOP_CODES) - fails} passed, {fails} failed")
    return 1 if fails else 0


def m9b_selftest():
    """9b (M9_PLAN 5.4): the driver's 9b rules flag a hand-made case of each stop, and nothing else."""
    row = lambda n, res: {"N": n, "result": res}
    eR = {"key": "k", "group": "R/g1_rewrite_B", "a4_outcome": "proved", "a4_N": 3}
    eRl = {"key": "k", "group": "R/control", "a4_outcome": "timeout", "a4_N": None}
    eF = {"key": "k", "group": "F_A", "m7_outcome": "timeout", "m7_unsat": [1, 2, 3, 4]}
    eB = {"key": "k", "group": "B"}
    proved = lambda n, **kw: dict({"outcome": "proved", "N": n, "per_N": [row(i, "unsat") for i in range(1, n)] +
                                   [row(n, "proved")]}, **kw)
    cases = [
        ("a decoder failure (group B)", eB, {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("a decoder failure (group R)", eR, {"outcome": "decoder_bug", "reason": "kernel"}, True),
        ("R: proved above 9a-4's N", eR, proved(4), True),
        ("R: no proof up to Nmax", eR, {"outcome": "no_proof_le_Nmax", "N": 10, "per_N": []}, True),
        ("R: UNSAT at 9a-4's N, then a timeout", eR,
         {"outcome": "timeout", "per_N": [row(1, "unsat"), row(2, "unsat"), row(3, "unsat"), row(4, "timeout")]}, True),
        ("R: the early exit at 9a-4's N", eR, {"outcome": "timeout", "per_N": [row(3, "early_exit"), row(4, "timeout")]}, True),
        ("R: a crash after passing 9a-4's N", eR, {"outcome": "crash", "cause": "oom", "last_N": 4}, True),
        ("F: a proof with nothing new where milestone 7 was UNSAT", eF,
         proved(3, elims_used={}, rules_used=[], propext_used=0), True),
        ("not in the expectations", None, proved(1), True),
        ("agree: R proved at 9a-4's N", eR, proved(3), False),
        ("agree: R proved below 9a-4's N", eR, proved(2), False),
        ("agree: R a timeout before 9a-4's N", eR, {"outcome": "timeout", "per_N": [row(1, "unsat"), row(2, "timeout")]}, False),
        ("agree: R a timeout at 9a-4's N", eR, {"outcome": "timeout", "per_N": [row(2, "unsat"), row(3, "timeout")]}, False),
        ("agree: R a memout at 9a-4's N", eR, {"outcome": "crash", "cause": "oom", "last_N": 3}, False),
        ("agree: R 9a-4 at a limit, now no proof", eRl, {"outcome": "no_proof_le_Nmax", "N": 10}, False),
        ("agree: F a proof with an elimination clause where milestone 7 was UNSAT", eF,
         proved(3, elims_used={"Or.elim": 1}, rules_used=[], propext_used=0), False),
        ("agree: F a proof with a generated rule", eF, proved(2, elims_used={}, rules_used=["r"], propext_used=0), False),
        ("agree: F a proof with a propext path", eF, proved(2, elims_used={}, rules_used=[], propext_used=1), False),
        ("agree: F a proof with nothing new above milestone 7's UNSAT N", eF, proved(5, elims_used={}), False),
        ("agree: B no proof", eB, {"outcome": "no_proof_le_Nmax", "N": 10}, False)]
    fails = 0
    for name, exp, r, want in cases:
        got = m9b_stop(exp, r)
        ok = bool(got) == want
        fails += not ok
        print(f"{'PASS' if ok else 'FAIL'} {name}: {got or 'no stop'}")
    print(f"driver 9b stop rules (M9_PLAN 5.4): {len(cases) - fails} passed, {fails} failed")
    return 1 if fails else 0


def die_with_parent():
    """preexec_fn: the child gets SIGKILL when the driver dies, so no shard is orphaned
    (an orphaned shard plus a new run caused a global OOM on 18 November)."""
    ctypes.CDLL("libc.so.6", use_errno=True).prctl(1, signal.SIGKILL)  # PR_SET_PDEATHSIG


def load(path):
    out = []
    if not os.path.exists(path):
        return out
    with open(path) as f:
        for l in f:
            try:
                out.append(json.loads(l))
            except json.JSONDecodeError:
                pass
    return out


def corpus(tier):
    return [r for r in load(os.path.join(ROOT, "eval", f"corpus_{tier}.jsonl")) if "header" not in r]


def spec(r, run):
    s = {"key": f"{run}:{r['id']}", "id": r["id"], "run": run, "tier": r["tier"], "thm": r["thm"],
         "H": r["H_main"] if run == "main" else r["H_full"], "baselines": run == "main",
         "H_main_size": len(r["H_main"])}
    if r["tier"] == "B":
        s["pos"], s["nctx"] = r["pos"], r["nctx"]
    return s


def r1b_sample():
    ids = [r["id"] for r in corpus("B")]
    return random.Random(SEED_R1B).sample(ids, N_R1B)


def named_specs():
    src = open(os.path.join(ROOT, "Test/EvalNamed.lean")).read()
    out = []
    for m in re.finditer(r'\("([\w-]+)", ``(\w+), \[([^\]]*)\], \[([^\]]*)\], "([^"]*)"\)', src):
        name, goal, hs, opts, expect = m.groups()
        H = [h.strip().lstrip("`") for h in hs.split(",") if h.strip()]
        H = [h if "." in h or h in ("maxL",) else h for h in H]
        H = ["EvalNamed.maxL" if h == "maxL" else h for h in H]
        out.append({"key": f"named:{name}", "id": name, "run": "named", "tier": "named",
                    "thm": f"EvalNamed.{goal}", "H": H, "baselines": False,
                    "opts": [o.strip().strip('"') for o in opts.split(",") if o.strip()],
                    "expect": expect})
    return out


def make_specs(kind):
    if kind == "named":
        return named_specs()
    A, B = corpus("A"), corpus("B")
    byid = {r["id"]: r for r in B}
    r1b = r1b_sample()
    if kind == "pilot":
        a = random.Random(SEED_PILOT_A).sample([r["id"] for r in A], PILOT_PER_TIER)
        b = random.Random(SEED_PILOT_B).sample([r["id"] for r in B], PILOT_PER_TIER)
        ida = {r["id"]: r for r in A}
        return ([spec(ida[i], "main") for i in a] + [spec(byid[i], "main") for i in b]
                + [spec(byid[i], "r1b") for i in r1b[:PILOT_R1B]])
    if kind == "full":
        return [spec(r, "main") for r in A] + [spec(r, "main") for r in B] + [spec(byid[i], "r1b") for i in r1b]
    raise SystemExit(f"unknown spec kind {kind}")


def git_commit():
    h = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    d = subprocess.run(["git", "status", "--porcelain", "--untracked-files=no"], cwd=ROOT,
                       capture_output=True, text=True).stdout.strip() != ""
    return h, d


def machine():
    """The machine's specifications, for the output header (§10.5 decision 4)."""
    def sh(*cmd):
        try:
            return subprocess.run(cmd, capture_output=True, text=True).stdout.strip()
        except OSError:
            return None
    lscpu = dict(l.split(":", 1) for l in sh("lscpu").splitlines() if ":" in l)
    mi = {l.split(":")[0]: int(l.split()[1]) for l in open("/proc/meminfo") if l.split()[1].isdigit()}
    cores = int(lscpu.get("Core(s) per socket", "0").strip() or 0) * int(lscpu.get("Socket(s)", "1").strip() or 1)
    return {"cpu": lscpu.get("Model name", "").strip(), "physical_cores": cores,
            "threads": os.cpu_count(), "ram_mib": mi.get("MemTotal", 0) // 1024,
            "swap_mib": mi.get("SwapTotal", 0) // 1024, "kernel": os.uname().release,
            "os": sh("sh", "-c", ". /etc/os-release; echo $PRETTY_NAME"),
            "systemd": (sh("systemctl", "--version") or "").splitlines()[0:1],
            "vm_overcommit_memory": open("/proc/sys/vm/overcommit_memory").read().strip()}


def headroom_mb(slice_name, cap_mb):
    """MemAvailable minus what the run slice may still take: memory left for the rest of
    the machine even if the slice grows to its cap."""
    avail = next(int(l.split()[1]) for l in open("/proc/meminfo") if l.startswith("MemAvailable:")) // 1024
    try:
        cur = int(open(os.path.join(CG, slice_name, "memory.current")).read()) // (1024 * 1024)
    except (OSError, ValueError):
        cur = 0
    return avail - max(0, cap_mb - cur)


def drop_markers(path, key):
    if not os.path.exists(path):
        return
    with open(path) as f:
        keep = [l for l in f if l.strip() and json.loads(l).get("key") != key]
    with open(path, "w") as f:
        f.writelines(keep)


def after_shard(cmd, outdir):
    if not cmd:
        return
    r = subprocess.run(["sh", "-c", cmd, "after-shard", outdir], cwd=ROOT)
    if r.returncode != 0:
        print(f"after-shard hook failed with {r.returncode} (run continues)", flush=True)


def fix_trailing(path):
    """Drop a trailing partial line (a shard killed while writing)."""
    if not os.path.exists(path):
        return
    with open(path, "rb+") as f:
        data = f.read()
        if data and not data.endswith(b"\n"):
            f.truncate(data.rfind(b"\n") + 1)


def oom_kills(slice_name):
    try:
        for l in open(os.path.join(CG, slice_name, "memory.events")):
            k, v = l.split()
            if k == "oom_kill":
                return int(v)
    except OSError:
        return None
    return 0


def with_baselines(outdir, rec):
    """A crash record gets the goal's baselines if the shard wrote them before it died
    (baselines run before the N loop, EVAL_PLAN 10.5 decision 2)."""
    for b in load(os.path.join(outdir, "baselines.jsonl")):
        if b.get("key") == rec["key"]:
            rec.update({k: v for k, v in b.items() if k != "key"})
    return rec


def append(path, obj):
    with open(path, "a") as f:
        f.write(json.dumps(obj, sort_keys=True) + "\n")
        f.flush()


def run(specs_path, outdir, shard_size, cap_mb, watchdog, hook=None, min_free=MIN_FREE_MB):
    os.makedirs(outdir, exist_ok=True)
    results, started, warmup = (os.path.join(outdir, f) for f in ("results.jsonl", "started.jsonl", "warmup.jsonl"))
    specs = load(specs_path)
    commit, dirty = git_commit()
    hdr = {"specs": os.path.abspath(specs_path), "n_specs": len(specs), "toolchain": "4.36.0",
           "git_commit": commit, "git_dirty": dirty, "shard_size": shard_size, "cap_mb": cap_mb,
           "watchdog_s": watchdog,
           "nmax": "per spec (field nmax: the goal's N in eval/final/, EVAL_PLAN 10.9 decision 6)" if any("nmax" in s for s in specs) else 10,
           # 10c: a spec's own limits (fields solver_s, loop_s), else milestone 7's
           "solver_s": sorted({s.get("solver_s", 20) for s in specs}) if any("solver_s" in s for s in specs) else 20,
           "loop_s": sorted({s.get("loop_s", 120) for s in specs}) if any("loop_s" in s for s in specs) else 120,
           "baseline_heartbeats": 200000, "sbe_max_depth": 10,
           "seeds": {"r1b": SEED_R1B, "pilot_A": SEED_PILOT_A, "pilot_B": SEED_PILOT_B},
           "parallel_shards": PARALLEL_SHARDS, "machine": machine(), "min_free_mb": min_free,
           "baseline_order": "before the solve_by_sat N loop (10.5 decision 2)",
           "sbe_like": "H + local hypotheses, no default lemmas, symm/exfalso off (10.5 decision 3)"}
    hpath = os.path.join(outdir, "header.json")
    if not os.path.exists(hpath):
        json.dump(hdr, open(hpath, "w"), indent=1, sort_keys=True)
    fix_trailing(results)
    done = {r["key"] for r in load(results)}
    # resume: a marker without a result from an earlier driver is a crash of unknown cause
    for r in load(started):
        if r["key"] not in done:
            last = max((x.get("N", 0) for x in load(started) if x["key"] == r["key"]), default=0)
            append(results, with_baselines(outdir, {"key": r["key"], "outcome": "crash", "cause": "unknown",
                                                    "found": "on resume", "last_N": last or None}))
            done.add(r["key"])
            print(f"resume: {r['key']} started earlier with no result: crash(shard, unknown)", flush=True)
    pending = [s for s in specs if s["key"] not in done]
    ref_path = os.environ.get("SOLVE_BY_SAT_EVAL_COMPARE") or None
    reference = load_reference(ref_path) if ref_path else None
    # 9a-3 (M9_PLAN 4.4): the stop rules against eval/m9a3/expect.jsonl, checked on every new result (exit 10)
    m9a3_path = os.environ.get("SOLVE_BY_SAT_EVAL_M9A3") or None
    m9a3 = {e["key"]: e for e in load(m9a3_path)} if m9a3_path else None
    m9a3_seen = set()
    # 9a-4 (M9_PLAN 6.3): the rerun's stop rule against eval/m9a4/expect.jsonl (exit 11)
    m9a4_path = os.environ.get("SOLVE_BY_SAT_EVAL_M9A4") or None
    m9a4 = {e["key"]: e for e in load(m9a4_path)} if m9a4_path else None
    # 9b (M9_PLAN 5.4): the stop rules against eval/m9b/expect.jsonl (exit 12)
    m9b_path = os.environ.get("SOLVE_BY_SAT_EVAL_M9B") or None
    m9b = {e["key"]: e for e in load(m9b_path)} if m9b_path else None
    # 9b-m (M9_PLAN 6.6): the stop rules against the part's expect file (exit 13)
    m9bm_path = os.environ.get("SOLVE_BY_SAT_EVAL_M9BM") or None
    m9bm = {e["key"]: e for e in load(m9bm_path)} if m9bm_path else None
    # 9a-5 (M9_PLAN 6.7): the stop rules against the part's expect file (exit 14)
    m9a5_path = os.environ.get("SOLVE_BY_SAT_EVAL_M9A5") or None
    m9a5 = {e["key"]: e for e in load(m9a5_path)} if m9a5_path else None
    # 9c (M9_PLAN 6.8): the stop rules against the part's expect file (exit 16)
    m9c_path = os.environ.get("SOLVE_BY_SAT_EVAL_M9C") or None
    m9c = {e["key"]: e for e in load(m9c_path)} if m9c_path else None
    # 9c-2 (M9_PLAN 6.10): the stop rules against the part's expect file (exit 17)
    m9c2_path = os.environ.get("SOLVE_BY_SAT_EVAL_M9C2") or None
    m9c2 = {e["key"]: e for e in load(m9c2_path)} if m9c2_path else None
    # 9b-2 (M9_PLAN 6.12): the stop rules against the part's expect file (exit 18)
    m9b2_path = os.environ.get("SOLVE_BY_SAT_EVAL_M9B2") or None
    m9b2 = {e["key"]: e for e in load(m9b2_path)} if m9b2_path else None
    # 10c (M10_PLAN 4.1): the stop rules against the part's expect file (exit 19)
    m10_path = os.environ.get("SOLVE_BY_SAT_EVAL_M10") or None
    m10 = {e["key"]: e for e in load(m10_path)} if m10_path else None

    def m9a3_check():
        if m9a3 is None and m9a4 is None and m9b is None and m9bm is None and m9a5 is None and m9c is None \
                and m9c2 is None and m9b2 is None and m10 is None:
            return None
        for r in load(results):
            if r["key"] in m9a3_seen:
                continue
            m9a3_seen.add(r["key"])
            for tag, table, rule, code in (("m9a3", m9a3, m9a3_stop, 10), ("m9a4", m9a4, m9a4_stop, 11),
                                           ("m9b", m9b, m9b_stop, 12), ("m9bm", m9bm, m9bm_stop, 13),
                                           ("m9a5", m9a5, m9a5_stop, 14), ("m9c", m9c, m9c_stop, 16),
                                           ("m9c2", m9c2, m9c2_stop, 17), ("m9b2", m9b2, m9b2_stop, 18),
                                           ("m10", m10, m10_stop, 19)):
                if table is None:
                    continue
                m = rule(table.get(r["key"]), r)
                if m:
                    append(os.path.join(outdir, "driver.jsonl"), {"stop": tag, "key": r["key"], "reason": m,
                                                                  "time": time.strftime("%Y-%m-%d %H:%M:%S")})
                    return (r["key"], m, code)
        return None
    print(f"{len(specs)} specs, {len(specs) - len(pending)} done, {len(pending)} to run", flush=True)
    # one driver at a time, machine-wide
    lock = open(os.path.join(ROOT, "eval", ".driver.lock"), "w")
    try:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        print("STOP: another eval driver is running", flush=True)
        return 6
    # solver inputs on disk, not in the tmpfs /tmp (which is RAM)
    tmpdir = os.path.join(os.path.abspath(outdir), "tmp")
    os.makedirs(tmpdir, exist_ok=True)
    env = dict(os.environ, TMPDIR=tmpdir)
    slice_name = f"evalrun{os.getpid()}.slice"
    keeper = subprocess.Popen(["systemd-run", "--user", "--scope", "-q", f"--slice={slice_name}",
                               "sleep", "infinity"], start_new_session=True, preexec_fn=die_with_parent)
    time.sleep(0.5)
    # the cap applies to the whole slice: shard, solver and keeper together
    subprocess.run(["systemctl", "--user", "set-property", "--runtime", slice_name,
                    f"MemoryMax={cap_mb}M", "MemorySwapMax=0"], check=True)
    t_start = time.monotonic()
    rc_all = 0
    # 9b-m (M9_PLAN 6.6): the slice's peak memory per shard attempt (memory.peak, reset through this descriptor
    # before each attempt), to peaks.jsonl; with --shard-size 1 it is each run's
    try:
        peak_fd = os.open(os.path.join(CG, slice_name, "memory.peak"), os.O_RDWR)
    except OSError:
        peak_fd = None
    try:
        for i in range(0, len(pending), shard_size):
            shard = pending[i:i + shard_size]
            shard_file = os.path.join(outdir, f"shard_{i // shard_size:04d}.jsonl")
            with open(shard_file, "w") as f:
                for s in shard:
                    f.write(json.dumps(s) + "\n")
            while True:
                fix_trailing(results)
                done = {r["key"] for r in load(results)}
                left = [s for s in shard if s["key"] not in done]
                if not left:
                    break
                n_started0 = len(load(started))
                oom0 = oom_kills(slice_name)
                if peak_fd is not None:
                    try:
                        os.write(peak_fd, b"reset\n")
                    except OSError:
                        pass
                p = subprocess.Popen(["systemd-run", "--user", "--scope", "-q", f"--slice={slice_name}",
                                      "-p", f"MemoryMax={cap_mb}M", "-p", "MemorySwapMax=0",
                                      EXE, "run", shard_file, results, started, warmup],
                                     cwd=ROOT, env=env, start_new_session=True,
                                     preexec_fn=die_with_parent)
                cur, since, killed, lowmem = None, None, False, None
                m9stop = None
                while p.poll() is None:
                    time.sleep(0.5)
                    if m9stop is None and (m9stop := m9a3_check()):
                        os.killpg(p.pid, signal.SIGKILL)
                        p.wait()
                        break
                    st = load(started)
                    if len(st) > n_started0 and st[-1]["key"] != cur:
                        cur, since = st[-1]["key"], time.monotonic()
                    hr = headroom_mb(slice_name, cap_mb)
                    if hr < min_free and lowmem is None:
                        lowmem = hr
                        print(f"STOP: memory outside the run slice is {hr} MB (< {min_free}); killing the shard", flush=True)
                        os.killpg(p.pid, signal.SIGKILL)
                    if (cur and since and time.monotonic() - since > watchdog and not killed
                            and cur not in {r["key"] for r in load(results)}):
                        print(f"watchdog: {cur} over {watchdog} s, killing the shard", flush=True)
                        os.killpg(p.pid, signal.SIGKILL)
                        killed = True
                rc = p.returncode
                if peak_fd is not None:
                    try:
                        pk = int(os.pread(peak_fd, 64, 0)) // (1024 * 1024)
                        ks = []
                        for r in load(started)[n_started0:]:
                            if r["key"] not in ks:
                                ks.append(r["key"])
                        append(os.path.join(outdir, "peaks.jsonl"), {"keys": ks, "peak_mb": pk, "rc": rc,
                                                                   "cap_mb": cap_mb})
                    except (OSError, ValueError):
                        pass
                shutil.rmtree(tmpdir, ignore_errors=True)   # inputs left by a killed solver
                os.makedirs(tmpdir, exist_ok=True)
                fix_trailing(results)
                if m9stop or (m9stop := m9a3_check()):
                    for k in sorted({r["key"] for r in load(started)[n_started0:]} - {r["key"] for r in load(results)}):
                        drop_markers(started, k)   # killed by the stop, not crashed: rerun on resume
                    print(stop_line(m9stop), flush=True)
                    return m9stop[2]
                if lowmem is not None:
                    fix_trailing(results)
                    done = {r["key"] for r in load(results)}
                    unfinished = sorted({r["key"] for r in load(started)[n_started0:]} - done)
                    for k in unfinished:
                        drop_markers(started, k)
                    append(os.path.join(outdir, "driver.jsonl"),
                           {"stop": "low_memory", "headroom_mb": lowmem, "unfinished_rerun": unfinished,
                            "time": time.strftime("%Y-%m-%d %H:%M:%S")})
                    return 7
                if rc == 0:
                    continue
                if rc in (3, 4, 6, 9):
                    what = {3: "decoder bug or solver error", 4: "harness error",
                            6: "a 4.2 stop rule, EVAL_PLAN 10.9 decision 9",
                            9: "an exactness stop rule, M8_PLAN 4.4 and 4.6"}[rc]
                    print(f"STOP: shard exited with {rc} ({what}; see results.jsonl)", flush=True)
                    return rc
                fix_trailing(results)
                done = {r["key"] for r in load(results)}
                lost, last_n = [], {}
                for r in load(started)[n_started0:]:
                    if r["key"] not in done:
                        if r["key"] not in lost:
                            lost.append(r["key"])
                        if "N" in r:
                            last_n[r["key"]] = r["N"]
                oom1 = oom_kills(slice_name)
                if killed:
                    cause = "watchdog"
                elif oom0 is not None and oom1 is not None and oom1 > oom0:
                    cause = "oom"
                elif rc < 0:
                    cause = f"signal {-rc}"
                else:
                    cause = f"exit {rc}"
                if not lost:
                    print(f"STOP: shard died ({cause}) with no started goal unfinished", flush=True)
                    return 5
                phases = {}
                for r in load(started)[n_started0:]:
                    if "phase" in r:
                        phases[r["key"]] = r["phase"]
                exact_stop = None
                for k in lost:
                    el = round(time.monotonic() - since, 1) if (k == cur and since) else None
                    rec = {"key": k, "outcome": "crash", "cause": cause, "last_N": last_n.get(k),
                           "phase": phases.get(k), "elapsed_s": el}
                    # 8d (M8_PLAN 4.6): a crash after N passed every N below it; against the reference
                    # run (SOLVE_BY_SAT_EVAL_COMPARE), that is UNSAT at a reference proof's N if below
                    if reference is not None:
                        m = crash_exactness(reference.get(k), rec["last_N"])
                        if m:
                            rec["stop"] = "exactness (M8_PLAN 4.4): " + m
                            exact_stop = exact_stop or (k, rec["stop"])
                    append(results, with_baselines(outdir, rec))
                    print(f"crash(shard, {cause}) on {k}", flush=True)
                if exact_stop:
                    print(f"STOP: {exact_stop[1]} on {exact_stop[0]} (an exactness stop rule, M8_PLAN 4.6)", flush=True)
                    return 9
                if (m9stop := m9a3_check()):
                    print(stop_line(m9stop), flush=True)
                    return m9stop[2]
                if cause not in ("oom", "watchdog"):
                    n_same = sum(1 for r in load(results) if r.get("outcome") == "crash" and r.get("cause") == cause)
                    if n_same >= 2:
                        print(f"STOP: crash cause {cause!r} repeated ({n_same} times)", flush=True)
                        return 8
            n_done = len({r['key'] for r in load(results)})
            print(f"shard {i // shard_size}: done; {n_done} results; {time.monotonic() - t_start:.0f} s", flush=True)
            after_shard(hook, outdir)
    finally:
        os.killpg(keeper.pid, signal.SIGKILL)
        append(os.path.join(outdir, "driver.jsonl"),
               {"wall_s": round(time.monotonic() - t_start, 1), "pending_at_start": len(pending),
                "results_at_end": len({r["key"] for r in load(results)})})
    return rc_all


def main():
    a = sys.argv[1:]
    if a[:1] == ["specs"]:
        with open(a[2], "w") as f:
            for s in make_specs(a[1]):
                f.write(json.dumps(s, sort_keys=True) + "\n")
        print(f"wrote {sum(1 for _ in open(a[2]))} specs to {a[2]}")
        return 0
    if a == ["exactness-selftest"]:
        return exactness_selftest()
    if a == ["m9a3-selftest"]:
        return m9a3_selftest()
    if a == ["m9a4-selftest"]:
        return m9a4_selftest()
    if a == ["m9b-selftest"]:
        return m9b_selftest()
    if a == ["m9bm-selftest"]:
        return m9bm_selftest()
    if a == ["m9a5-selftest"]:
        return m9a5_selftest()
    if a == ["m9c-selftest"]:
        return m9c_selftest()
    if a == ["m9c2-selftest"]:
        return m9c2_selftest()
    if a == ["m9b2-selftest"]:
        return m9b2_selftest()
    if a == ["m10-selftest"]:
        return m10_selftest()
    if a[:1] == ["run"]:
        opts = dict(zip(a[3::2], a[4::2]))
        return run(a[1], a[2], int(opts.get("--shard-size", SHARD_SIZE)),
                   int(opts.get("--cap-mb", CAP_MB)), int(opts.get("--watchdog", WATCHDOG_S)),
                   opts.get("--after-shard"), int(opts.get("--min-free-mb", MIN_FREE_MB)))
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main())
