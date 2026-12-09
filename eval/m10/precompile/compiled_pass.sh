#!/usr/bin/env bash
# 10a-2 step 7 (M10_PLAN 7.1): every Lean test file that Test/run_all.sh runs directly, run as run_all runs it
# (`lake env lean`, the same environment and limits) but with the precompiled library loaded (`--plugin`), as a user's
# editor and `lake build` load it. run_all itself runs them interpreted: `lake env lean` loads no shared library.
# The Lean suites with -D flags (m8c1_lean.sh, m9a1_lean.sh, …) are not repeated here.
# usage: eval/m10/precompile/compiled_pass.sh > eval/m10/precompile/compiled_pass.log 2>&1
cd "$(dirname "$0")/../../.."
P=--plugin=.lake/build/lib/libSolveBySat_SolveBySat.so
status=0
run() { echo "== $*"; local s=$(date +%s); "$@"; local rc=$?; echo "exit $rc; $(( $(date +%s) - s )) s"; [ $rc = 0 ] || status=1; }
for f in M2 M3 M4Lean M5Lean M7Lean M8Probe M8C1Lean M9Lean M9a5Lean M9cLean M9c2Lean M9c2Fix M9b2Lean M9Defaults; do
  run lake env lean $P Test/$f.lean
done
for f in M10Search M10Feedback M10Heartbeats M10Bang M10Classical M10TryThis; do
  run timeout 3600 lake env lean $P Test/$f.lean
done
for f in M10Timeout M10Cancel; do
  run env SOLVE_BY_SAT_SOLVER=Test/m10_slow_solver.py SOLVE_BY_SAT_SLOW_ABOVE=1000 timeout 1800 lake env lean $P Test/$f.lean
done
echo "compiled pass: exit status $status"
exit $status
