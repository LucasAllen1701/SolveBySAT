#!/usr/bin/env bash
# 9c-2, M9_PLAN 6.11 decision 5: the checks before the pilot, after the fix (not the full run_all).
#   setsid nohup Test/m9c2_fixchecks.sh > eval/m9c2/fix_checks.log 2>&1 &
cd "$(dirname "$0")/.."
t0=$(date +%s); status=0
echo "fix checks: tree $(git rev-parse --short HEAD), $(date '+%Y-%m-%d %H:%M')"
echo "== full build of every test target"
# 10b (M10_PLAN 7.2, decision 2): the Lean test files run compiled, as users run the tactic: the package's shared
# library as a plugin (a bare `lake env lean` runs the tactic interpreted)
SBS_PLUGIN=--plugin=.lake/build/lib/libSolveBySat_SolveBySat.so
lake build SolveBySat SolveBySat:shared test_m0 test_m1 test_m4 test_m5 bench test_countonly test_m8diag eval_run m8b_dimacs73 \
  Test.EvalNamed test_m9diff test_m9bdiff test_m9a5diff Test.MathBench Test.MathBench2 Test.MathBench3 test_m9cdiff \
  test_m9c2diff Test.M8Probe 2>&1 | tail -1
[ "${PIPESTATUS[0]}" = 0 ] || status=1
echo "== 9c-2 off-switch"
Test/m9c2_offswitch.sh || status=1
echo "== Test/M9c2Lean.lean"
lake env lean $SBS_PLUGIN Test/M9c2Lean.lean && echo "PASS M9c2Lean" || status=1
echo "== Test/M9c2Fix.lean"
lake env lean $SBS_PLUGIN Test/M9c2Fix.lean && echo "PASS M9c2Fix" || status=1
echo "== test_m9c2diff"
.lake/build/bin/test_m9c2diff 600 4 || status=1
echo "== the Lean suite at 800000 heartbeats"
Test/m9c2_lean.sh | grep -E "^FAIL|^PASS|^GAINED|^LOWER|^CHANGED|^Lean suite" || status=1
echo "== 9c-2 stop rules"
python3 Test/eval_driver.py m9c2-selftest | grep -E "^FAIL|^driver 9c-2" || status=1
echo "fix checks: exit status $status; $(( ($(date +%s) - t0) / 60 )) min"
exit $status
