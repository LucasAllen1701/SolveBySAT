#!/usr/bin/env bash
# 9a-4 (M9_PLAN 6.3): the Lean suite with `rewrite` (and `iffEq`) on, with `rewriteTrim` off and on, each
# with the bounds model check (solve_by_sat.checkBounds) and every other option at its default. Each call
# appends its outcome to a log (the testing option solve_by_sat.outcomeLog): proved, with the least proof
# size (every smaller N solved until there is no proof), or "no proof" at its N, or another error. The two
# settings must give the same outcome and the same least size at every call: no proof lost, every N
# unchanged. A decoder, internal or model-check error fails the check, except at a call under a testing mutation.
# Also printed: the calls with rules, and those where trimming left some out.
set -uo pipefail
cd "$(dirname "$0")/.."
# 10b (M10_PLAN 7.2, decision 2): the Lean test files run compiled, as users run the tactic: the package's shared
# library as a plugin (a bare `lake env lean` runs the tactic interpreted)
SBS_PLUGIN=--plugin=.lake/build/lib/libSolveBySat_SolveBySat.so
lake build SolveBySat SolveBySat:shared Test.EvalNamed >/dev/null || exit 1
files="Test/M2.lean Test/M3.lean Test/M4Lean.lean Test/M5Lean.lean Test/M7Lean.lean Test/M8Probe.lean Test/M8C1Lean.lean Test/M9Lean.lean"
tmp=$(mktemp -d "$PWD/eval/.m9a4lean.XXXXXX")
[ -z "${M9A4_KEEP:-}" ] && trap 'rm -rf "$tmp"' EXIT
status=0
declare -A flags=(
  [rw]="-Dsolve_by_sat.rewrite=true -Dsolve_by_sat.iffEq=true -Dsolve_by_sat.rewriteTrim=false"
  [trim]="-Dsolve_by_sat.rewrite=true -Dsolve_by_sat.iffEq=true -Dsolve_by_sat.rewriteTrim=true")
for s in rw trim; do
  for f in $files; do
    b=$(basename $f)
    out="$tmp/$s.$b.out"; : > "$out"
    lake env lean $SBS_PLUGIN ${flags[$s]} -Dsolve_by_sat.checkBounds=true -Dsolve_by_sat.outcomeLog="$out" "$f" > "$tmp/$s.$b.log" 2>&1
    # a decoder, internal or model-check error is a bug, except at a call under a testing mutation (M9Lean's
    # mutation checks expect the decoder to reject the mutant; those calls are marked `mutant` in the log, and
    # their outcomes are still compared below)
    if grep -v " mutant " "$tmp/$s.$b.out" | grep -qE "decoder failed|solve_by_sat: internal|violates the node bounds"; then
      echo "FAIL $s $f: a decoder, internal or model-check error"
      grep -v " mutant " "$tmp/$s.$b.out" | grep -m3 -E "decoder failed|internal|node bounds"; status=1
    fi
  done
done
python3 - "$tmp" $files <<'PY' || status=1
import sys, os
d, files = sys.argv[1], [os.path.basename(f) for f in sys.argv[2:]]
bad = 0; calls = proved = noproof = other = withRules = trimmed = 0
for b in files:
    rd = {s: [l.rstrip("\n") for l in open(os.path.join(d, f"{s}.{b}.out"))] for s in ("rw", "trim")}
    # sorted: theorem bodies are elaborated in parallel, so the order of the lines is not fixed
    oc = {s: sorted(l for l in rd[s] if " # " not in l) for s in rd}
    if oc["rw"] != oc["trim"]:
        bad += 1
        print(f"FAIL {b}: outcomes differ between rewriteTrim off and on")
        for x, y in zip(oc["rw"], oc["trim"]):
            if x != y: print(f"    off: {x}\n    on:  {y}")
        if len(oc["rw"]) != len(oc["trim"]): print(f"    {len(oc['rw'])} calls off, {len(oc['trim'])} on")
    n = len(oc["rw"]); p = sum(" proof least " in l for l in oc["rw"]); q = sum(" noproof " in l for l in oc["rw"])
    mut = sum(" mutant " in l for l in oc["rw"])
    calls += n; proved += p; noproof += q; other += n - p - q
    t = [l for l in rd["trim"] if " # rules " in l]
    w = sum(1 for l in t if not l.endswith(" rules 0 left out 0"))
    k = sum(1 for l in t if not l.endswith(" left out 0"))
    withRules += w; trimmed += k
    print(f"{b}: {n} calls ({p} proved, {q} no proof, {n - p - q} other errors, {mut} under a testing mutation) equal off and on; "
          f"with rules {w}, with rules left out {k}")
print(f"Lean suite, rewriteTrim off and on: {calls} calls ({proved} proved with the same least size, {noproof} no proof, "
      f"{other} other errors, all equal); {withRules} calls with rules, {trimmed} with rules left out")
sys.exit(1 if bad else 0)
PY
[ -n "${M9A4_KEEP:-}" ] && echo "logs kept in $tmp"
[ $status -eq 0 ] && echo "PASS Lean suite with rewriteTrim: no proof lost, every least N unchanged, the model check passes" \
  || echo "FAIL Lean suite with rewriteTrim"
exit $status
