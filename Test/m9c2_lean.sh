#!/usr/bin/env bash
# 9c-2 (M9_PLAN 6.10): the Lean suite with both 9c-2 options off and on, `induction` on in both, each with the bounds
# model check (solve_by_sat.checkBounds) and every other option at its default. "On" is `inductionProofFields` and
# `inductionUsing` = Nat.strongRecOn (the principle 6.10 names). Each call appends its outcome to a log (the testing
# option solve_by_sat.outcomeLog): proved, with the least proof size (every smaller N solved until there is no proof),
# "no proof" at its N, or another error. With both on: no proof lost, and every proof at the same least size or lower.
# A call whose expected failure becomes a proof is listed (its expectation in the file is not changed). A decoder,
# internal or model-check error fails the check, except at a call under a testing mutation. An option set in a call
# keeps its value in both settings. M9C2_KEEP=1 keeps the logs. The files are 9c's suite, Test/M9cLean.lean and
# Test/M9c2Lean.lean.
set -uo pipefail
cd "$(dirname "$0")/.."
# 10b (M10_PLAN 7.2, decision 2): the Lean test files run compiled, as users run the tactic: the package's shared
# library as a plugin (a bare `lake env lean` runs the tactic interpreted)
SBS_PLUGIN=--plugin=.lake/build/lib/libSolveBySat_SolveBySat.so
lake build SolveBySat SolveBySat:shared Test.EvalNamed >/dev/null || exit 1
files="Test/M2.lean Test/M3.lean Test/M4Lean.lean Test/M5Lean.lean Test/M7Lean.lean Test/M8Probe.lean Test/M8C1Lean.lean Test/M9Lean.lean Test/M9a5Lean.lean Test/M9cLean.lean Test/M9c2Lean.lean"
tmp=$(mktemp -d "$PWD/eval/.m9c2lean.XXXXXX")
[ -z "${M9C2_KEEP:-}" ] && trap 'rm -rf "$tmp"' EXIT
status=0
# maxHeartbeats 800000 in both settings (the owner's decision, 4 December 2026): at the default 200000, Test/M8Probe.lean's
# P2 times out in both settings (in 9c's after its outcome line, with the 9c-2 options before it), and M8C1Lean's L1 with
# the 9c-2 options after its line; NOTES.md, "9c-2", step 6. The default-heartbeat run: eval/m9c2/lean_suite_default_hb.log.
declare -A flags=([off]="-DmaxHeartbeats=800000 -Dsolve_by_sat.induction=true" [on]="-DmaxHeartbeats=800000 -Dsolve_by_sat.induction=true -Dsolve_by_sat.inductionProofFields=true -Dsolve_by_sat.inductionUsing=Nat.strongRecOn")
for s in off on; do
  for f in $files; do
    b=$(basename $f)
    out="$tmp/$s.$b.out"; : > "$out"
    lake env lean $SBS_PLUGIN ${flags[$s]} -Dsolve_by_sat.checkBounds=true -Dsolve_by_sat.outcomeLog="$out" "$f" > "$tmp/$s.$b.log" 2>&1
    if grep -v " mutant " "$out" | grep -qE "decoder failed|solve_by_sat: internal|violates the node bounds"; then
      echo "FAIL $s $f: a decoder, internal or model-check error"
      grep -v " mutant " "$out" | grep -m3 -E "decoder failed|internal|node bounds"; status=1
    fi
  done
done
python3 - "$tmp" $files <<'PY' || status=1
import sys, os, re
d, files = sys.argv[1], [os.path.basename(f) for f in sys.argv[2:]]
bad = 0; calls = same = lower = gained = noproof = other = changedOther = 0
for b in files:
    rd = {s: sorted(l.rstrip("\n") for l in open(os.path.join(d, f"{s}.{b}.out")) if " # " not in l) for s in ("off", "on")}
    def parse(lines):
        m = {}
        for l in lines:
            pos, rest = l.split(" ", 1)
            m.setdefault(pos, []).append(rest)
        return m
    off, on = parse(rd["off"]), parse(rd["on"])
    if sorted(off) != sorted(on):
        bad += 1; print(f"FAIL {b}: the calls differ ({len(off)} off, {len(on)} on)"); continue
    for pos in sorted(off):
        for x, y in zip(sorted(off[pos]), sorted(on[pos])):
            calls += 1
            mx = re.search(r"proof least (\d+)", x); my = re.search(r"proof least (\d+)", y)
            if mx:
                if not my:
                    bad += 1; print(f"FAIL {b} {pos}: proof lost: off '{x}', on '{y}'")
                elif int(my.group(1)) > int(mx.group(1)):
                    bad += 1; print(f"FAIL {b} {pos}: least size {mx.group(1)} off, {my.group(1)} on")
                elif int(my.group(1)) < int(mx.group(1)):
                    lower += 1; print(f"LOWER {b} {pos}: least size {mx.group(1)} off, {my.group(1)} on")
                else: same += 1
            elif my:
                gained += 1; print(f"GAINED {b} {pos}: '{x}' off, proof least {my.group(1)} on (expectation unchanged)")
            elif x == y:
                if " noproof " in " " + x + " ": noproof += 1
                else: other += 1
            else:
                changedOther += 1; print(f"CHANGED {b} {pos}: '{x}' off, '{y}' on")
print(f"Lean suite, 9c-2 options off and on (induction on): {calls} calls; {same} proved at the same least size, {lower} lower, "
      f"{gained} expected failures that became proofs, {noproof} no proof in both, {other} other errors in both, "
      f"{changedOther} other outcomes changed")
sys.exit(1 if bad else 0)
PY
[ -n "${M9C2_KEEP:-}" ] && echo "logs kept in $tmp"
[ $status -eq 0 ] && echo "PASS Lean suite with inductionProofFields and inductionUsing on (no proof lost, no least size higher)" || echo "FAIL Lean suite with inductionProofFields and inductionUsing on"
exit $status
