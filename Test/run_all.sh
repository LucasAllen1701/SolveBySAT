#!/usr/bin/env bash
# Build and run the acceptance tests of every milestone implemented so far.
set -euo pipefail
cd "$(dirname "$0")/.."
log=$(mktemp)
# 10b (M10_PLAN 7.2, decision 2): the Lean test files run compiled, as users run the tactic: the package's shared
# library as a plugin (a bare `lake env lean` runs the tactic interpreted)
SBS_PLUGIN=--plugin=.lake/build/lib/libSolveBySat_SolveBySat.so
if ! lake build SolveBySat SolveBySat:shared test_m0 test_m1 test_m4 test_m5 bench test_countonly test_m8diag eval_run m8b_dimacs73 Test.EvalNamed test_m9diff test_m9bdiff test_m9a5diff Test.MathBench2 Test.MathBench3 Test.MathBench4 test_m9cdiff test_m9c2diff test_m9b2diff Test.M10Util >"$log" 2>&1; then
  grep -v '^trace' "$log"; rm -f "$log"; exit 1
fi
grep -v '^trace' "$log" | tail -1; rm -f "$log"
status=0
for t in test_m0 test_m1 test_m4 test_m5 test_countonly test_m8diag; do
  echo "== $t"
  ".lake/build/bin/$t" || status=1
done
for f in Test/M2.lean Test/M3.lean Test/M4Lean.lean Test/M5Lean.lean Test/M7Lean.lean Test/M8Probe.lean Test/M8C1Lean.lean Test/M9Lean.lean; do
  echo "== $f"
  lake env lean $SBS_PLUGIN "$f" || status=1
done
# 8c-1 (M8_PLAN 3.1, 3.4.5, 3.5, 4.4): the differentials with the milestone 8 flags set (the runs above
# hold the mutation checks), the off-switch, and the Lean suite in three settings with the model check
for cfg in m8off r1 r1r2; do
  echo "== test_m1, test_m5: $cfg"
  .lake/build/bin/test_m1 1500 4 "$cfg" | grep -E "^(FAIL|MISMATCH)|differential|^M1:" || status=1
  .lake/build/bin/test_m5 3000 4 "$cfg" | grep -E "^(FAIL|MISMATCH)|differential|^M5:" || status=1
done
# 8d (M8_PLAN 4.6): the exactness comparison flags a hand-made disagreement in each stop case
echo "== exactness comparison"
# (pipefail: a failing self-test fails the pipeline)
.lake/build/bin/eval_run exactness-selftest | grep -E "^FAIL|^exactness" || status=1
python3 Test/eval_driver.py exactness-selftest | grep -E "^FAIL|^driver exactness" || status=1
# (9a-1, M9_PLAN 2.2: the same off-switch holds with every milestone 9 option off, their default)
echo "== off-switch (milestone 8 flags and milestone 9 options off)"
Test/m8c1_offswitch.sh || status=1
echo "== Lean suite, three settings"
Test/m8c1_lean.sh || status=1
# 9a-1 (M9_PLAN 2.2): the Lean suite with iffEq off and on, with the model check
echo "== Lean suite, iffEq off and on"
Test/m9a1_lean.sh || status=1
# 9a-2 (M9_PLAN 3.2): the differentials with rules made by the tactic's generation code (and the
# selection mutation), and the Lean suite with rewrite off, on, and with selection dropped
echo "== test_m9diff"
.lake/build/bin/test_m9diff 600 4 || status=1
echo "== Lean suite, rewrite off, on, and selection dropped"
M9A2_KEEP=1 Test/m9a2_lean.sh > eval/.m9a2_lean_last.log 2>&1; r=$?
cat eval/.m9a2_lean_last.log
d=$(grep -o "logs kept in .*" eval/.m9a2_lean_last.log | sed 's/logs kept in //')
python3 Test/m9a2_classify.py "$d" || r=1
rm -rf "$d" eval/.m9a2_lean_last.log
[ $r -eq 0 ] || status=1
# 9a-3 (M9_PLAN 4.4): the driver's 9a-3 stop rules flag a hand-made case of each stop, and end to end
echo "== 9a-3 stop rules"
Test/m9a3_stopcheck.sh | grep -E "^FAIL|^PASS 9a-3|^driver 9a-3" || status=1
# 9a-4 (M9_PLAN 6.3): the off-switch with rewrite on and rewriteTrim off (9a-3's DIMACS), and the Lean suite with
# rewriteTrim off and on (no proof lost, every least N unchanged, the model check); the differentials with
# trimming and its mutation check are in test_m9diff above
echo "== 9a-4 off-switch (rewriteTrim off)"
Test/m9a4_offswitch.sh || status=1
echo "== Lean suite, rewriteTrim off and on"
Test/m9a4_lean.sh || status=1
# 9a-4 (M9_PLAN 6.3): the driver's 9a-4 stop rule (exit 11) by hand-made cases and end to end
echo "== 9a-4 stop rule"
Test/m9a4_stopcheck.sh | grep -E "^FAIL|^PASS" || status=1
# 9b (M9_PLAN 5.2, 5.4, amendment 6.5): the off-switch with rewrite on (9a-4's DIMACS, cases off; the 54 encodings
# with every option off are Test/m8c1_offswitch.sh's above), the differentials with elimination clauses (fix 1, the
# node bounds on models, the four mutation checks), the Lean suite with cases off and on (the Lean tests of 5.2
# are in Test/M9Lean.lean above), and the driver's 9b stop rules (exit 12)
echo "== 9b off-switch (cases off)"
Test/m9b_offswitch.sh || status=1
echo "== test_m9bdiff"
.lake/build/bin/test_m9bdiff 600 4 || status=1
echo "== Lean suite, cases off and on"
Test/m9b_lean.sh | grep -E "^FAIL|^PASS|^GAINED|^LOWER|^CHANGED|^Lean suite" || status=1
echo "== 9b stop rules"
Test/m9b_stopcheck.sh | grep -E "^FAIL|^PASS" || status=1
# 9b-m (M9_PLAN 6.6): the driver's 9b-m stop rules (exit 13) by hand-made cases
echo "== 9b-m stop rules"
python3 Test/eval_driver.py m9bm-selftest | grep -E "^FAIL|^driver 9b-m" || status=1
# 9a-5 (M9_PLAN 6.7): the fix to the liberal variant (its regression test and mutation check are in Test/M9Lean.lean
# above); the middle variant: hand-made forests with a mutation check per condition, the differentials with each
# version and the containments, the off-switch (rewriteMiddle off; the 54 and the 20 in rwtrim are above), and the
# Lean tests (two of the five goals, kernel-checked)
echo "== test_m9a5diff"
.lake/build/bin/test_m9a5diff 600 4 || status=1
echo "== 9a-5 off-switch (rewriteMiddle off)"
Test/m9a5_offswitch.sh || status=1
echo "== Test/M9a5Lean.lean"
lake env lean $SBS_PLUGIN Test/M9a5Lean.lean || status=1
# 9a-5 (M9_PLAN 6.7, step 4): the driver's 9a-5 stop rules (exit 14) by hand-made cases
echo "== 9a-5 stop rules"
python3 Test/eval_driver.py m9a5-selftest | grep -E "^FAIL|^driver 9a-5" || status=1
# 9c (M9_PLAN 6.8, amendment 6.9): induction off changes nothing (the 54, and the 20 in rwtrimcases against 9b's code);
# the differentials with induction rules (Reference extended, Nat-, List- and Bool-like types) and the four mutation
# checks; the Lean tests; the Lean suite with induction off and on; the driver's 9c stop rules (exit 16)
echo "== 9c off-switch (induction off)"
Test/m9c_offswitch.sh || status=1
echo "== test_m9cdiff"
.lake/build/bin/test_m9cdiff 600 4 || status=1
echo "== Test/M9cLean.lean"
lake env lean $SBS_PLUGIN Test/M9cLean.lean || status=1
echo "== the Lean suite with induction off and on"
Test/m9c_lean.sh | grep -E "^FAIL|^PASS|^GAINED|^LOWER|^CHANGED|^Lean suite" || status=1
echo "== 9c stop rules"
python3 Test/eval_driver.py m9c-selftest | grep -E "^FAIL|^driver 9c" || status=1
# 9c-2 (M9_PLAN 6.10): inductionUsing empty and inductionProofFields off change nothing (the 54, and the 20 in
# rwtrimcasesind against 9c's code); the differentials with listed principles and proof fields (Reference's
# substituted-slot rule explicit) and the four mutation checks; the Lean tests; the Lean suite with both options off and
# on (induction on); the driver's 9c-2 stop rules (exit 17)
echo "== 9c-2 off-switch (inductionUsing empty, inductionProofFields off)"
Test/m9c2_offswitch.sh || status=1
echo "== test_m9c2diff"
.lake/build/bin/test_m9c2diff 600 4 || status=1
echo "== Test/M9c2Lean.lean"
lake env lean $SBS_PLUGIN Test/M9c2Lean.lean || status=1
echo "== Test/M9c2Fix.lean (M9_PLAN 6.11: case hypotheses preprocessed, instances, the mutation noPreprocess)"
lake env lean $SBS_PLUGIN Test/M9c2Fix.lean || status=1
echo "== the Lean suite with inductionProofFields and inductionUsing off and on"
Test/m9c2_lean.sh | grep -E "^FAIL|^PASS|^GAINED|^LOWER|^CHANGED|^Lean suite" || status=1
echo "== 9c-2 stop rules"
python3 Test/eval_driver.py m9c2-selftest | grep -E "^FAIL|^driver 9c-2" || status=1
# 9b-2 (M9_PLAN 6.12, 6.13): byCases and byContra off change nothing (the 54, and the 20 at N = 3 and 5 in
# rwtrimcasesindpf against the code before 9b-2); the differentials with excluded-middle clauses and contradiction
# rules, and the mutation checks link, scope and sb; the Lean tests (with the mutations em, link, scope); the Lean
# suite with both options off and on; the driver's 9b-2 stop rules (exit 18)
echo "== 9b-2 off-switch (byCases, byContra off)"
Test/m9b2_offswitch.sh || status=1
echo "== test_m9b2diff"
.lake/build/bin/test_m9b2diff 600 4 || status=1
echo "== Test/M9b2Lean.lean"
lake env lean $SBS_PLUGIN Test/M9b2Lean.lean || status=1
echo "== the Lean suite with byCases and byContra off and on"
Test/m9b2_lean.sh | grep -E "^FAIL|^PASS|^GAINED|^LOWER|^CHANGED|^Lean suite" || status=1
echo "== 9b-2 stop rules"
python3 Test/eval_driver.py m9b2-selftest | grep -E "^FAIL|^driver 9b-2" || status=1
# The defaults stage (M9_PLAN 6.14): the defaults themselves (unpinned): one goal through each option on by
# default, inductionProofFields following induction, no induction rule on an instance binder, the axioms
echo "== Test/M9Defaults.lean"
lake env lean $SBS_PLUGIN Test/M9Defaults.lean || status=1
# Milestone 10, stage 10a (M10_PLAN 2): the Lean tests of the features (N search, feedback, the heartbeat message,
# solve_by_sat!, classical, "Try this" with the re-elaboration test); the time limit and cancellation with the test
# solver Test/m10_slow_solver.py (a CNF of more than 1000 clauses gets no answer). Each is capped (a hang fails).
for f in M10Search M10Feedback M10Heartbeats M10Bang M10Classical M10TryThis; do
  echo "== Test/$f.lean"
  timeout 3600 lake env lean $SBS_PLUGIN "Test/$f.lean" || status=1
done
for f in M10Timeout M10Cancel; do
  echo "== Test/$f.lean (test solver)"
  SOLVE_BY_SAT_SOLVER=Test/m10_slow_solver.py SOLVE_BY_SAT_SLOW_ABOVE=1000 timeout 1800 lake env lean $SBS_PLUGIN "Test/$f.lean" || status=1
done
# Milestone 10, 10d-fix (M10_PLAN 7.5): the list optional, the solver's own time limit, a constant whose proof is still
# being elaborated (M10dFix); the encoding stopped on cancellation and at the deadline, solve_by_sat!'s phases, the other
# stages, with their mutation checks (M10Stop); a solver's `c UNKNOWN` answer is the time limit (M10Unknown, with the
# fake solver Test/m10_unknown_solver.py)
for f in M10dFix M10Stop; do
  echo "== Test/$f.lean"
  timeout 1800 lake env lean $SBS_PLUGIN "Test/$f.lean" || status=1
done
echo "== Test/M10Unknown.lean (fake solver)"
SOLVE_BY_SAT_SOLVER=Test/m10_unknown_solver.py timeout 600 lake env lean $SBS_PLUGIN Test/M10Unknown.lean || status=1
# Milestone 10, 10d-fix-2 (M10_PLAN 7.6.4): an error while solving ends the call with its N, its stage and the summary
# (M10Fix2, with injected errors; M10Fix2Solver, a solver path that cannot be started); the pinned call leaves out an
# empty list (M10Fix2)
echo "== Test/M10Fix2.lean"
timeout 1800 lake env lean $SBS_PLUGIN Test/M10Fix2.lean || status=1
echo "== Test/M10Fix2Solver.lean (a solver that cannot be started)"
SOLVE_BY_SAT_SOLVER=/nonexistent/cadical timeout 600 lake env lean $SBS_PLUGIN Test/M10Fix2Solver.lean 2>/dev/null || status=1
# Milestone 10, 10d-fix-3 (M10_PLAN 7.7): the solver started with posix_spawn (no fork), the record of each start, the
# mutation check spawnMutant = "fork", the same answers and exit statuses both ways, the kill and the reaping, a solver
# that cannot be started
echo "== Test/M10Spawn.lean"
timeout 1800 lake env lean $SBS_PLUGIN Test/M10Spawn.lean || status=1
# Milestone 10, 10d-fix-4 (M10_PLAN 7.8.1, item 3): without its native code (a bare `lake env lean`) the tactic ends the
# call with an error that says how to run it compiled, before it starts the solver (M10Native compiled, with the
# testing-only nativeMutant; Test/m10_native.sh: the real bare run, and its mutation check, where Lean aborts)
echo "== Test/M10Native.lean"
timeout 1800 lake env lean $SBS_PLUGIN Test/M10Native.lean || status=1
echo "== Test/m10_native.sh (a bare lake env lean)"
Test/m10_native.sh || status=1
# Milestone 10, stage 10b (M10_PLAN 3, 7.2): the user guide. Every ```lean block of README.md appears in
# Test/Readme.lean, verbatim and in order, and a block marked "readme: output" or "readme: fails" is guarded there by
# the message the README shows; Test/Readme.lean compiles (the blocks marked "fails" are checked to fail).
# 10d-fix-2 (M10_PLAN 7.6): the grouped options, with the repeated-option error's mutation check (M10Groups); the
# attribute @[solve_by_sat] (M10Attr); exporting the SAT problem and importing a solution, with the clause check's
# mutation check (M10Export)
for f in M10Groups M10Attr M10Export; do
  echo "== Test/$f.lean"
  timeout 1800 lake env lean $SBS_PLUGIN "Test/$f.lean" || status=1
done
echo "== README.md (Test/readme_check.py, Test/Readme.lean)"
python3 Test/readme_check.py || status=1
# The guide's examples run under the defaults (feedback and suggestions on): their output is shown only on a failure.
if readme_out=$(timeout 1800 lake env lean $SBS_PLUGIN Test/Readme.lean 2>&1); then
  echo "Test/Readme.lean: every block compiles, the marked ones with their messages"
else
  echo "$readme_out"; echo "Test/Readme.lean: FAIL"; status=1
fi
# Milestone 10, 10e-1 (M10_PLAN 7.9): ENCODER.md's worked example (its section 12), verbatim, with its answers and sizes
echo "== Test/Encoder.lean"
timeout 600 lake env lean $SBS_PLUGIN Test/Encoder.lean || status=1
# Milestone 10, stage 10c (M10_PLAN 4.1, 7.3): the driver's 10c stop rules (exit 19) flag each hand-made stop, and nothing
# else
echo "== 10c stop rules"
python3 Test/eval_driver.py m10-selftest | grep -E "^FAIL|^driver 10c" || status=1
exit $status
