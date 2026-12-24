#!/usr/bin/env bash
# Milestone 10, 10d-fix-4 (M10_PLAN 7.8.1, item 3): a bare `lake env lean` (no --plugin), where the tactic is interpreted
# and its native code (with the C functions that start the solver) is not loaded.
# 1. Test/M10NativeBare.lean: every call ends with the error that says how to run the tactic compiled; Lean survives
#    (exit status 0: the guards hold).
# 2. The mutation check, Test/M10NativeBareSkip.lean (solve_by_sat.nativeMutant = "skip", the check left out): Lean
#    aborts with the interpreter's "Could not find native implementation", as before 10d-fix-4.
# Run from the repository's root, after `lake build SolveBySat Test.Pin`. Exit status 0 when both hold.
set -u
cd "$(dirname "$0")/.."
status=0
out=$(timeout 1800 lake env lean Test/M10NativeBare.lean 2>&1); code=$?
echo "$out"
if [ $code -eq 0 ]; then echo "m10_native: 1. the bare run: the error, Lean survives (exit 0): OK"
else echo "m10_native: 1. the bare run: FAIL (exit $code)"; status=1; fi
out=$(timeout 1800 lake env lean Test/M10NativeBareSkip.lean 2>&1); code=$?
if [ $code -ge 128 ] && [ $code -ne 137 ] && echo "$out" | grep -q "Could not find native implementation of external declaration 'SolveBySat.spawnAvailable'"; then
  echo "m10_native: 2. the mutation check (check left out): Lean aborts (exit $code): OK"
else
  echo "$out" | tail -5
  echo "m10_native: 2. the mutation check: FAIL (exit $code; expected an abort with the interpreter's message)"; status=1
fi
exit $status
