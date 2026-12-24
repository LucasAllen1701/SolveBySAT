/-
Milestone 10, 10d-fix-4 (M10_PLAN 7.8.1, item 3): a call whose native code is not loaded.

In a bare `lake env lean FILE` (no `--plugin`) the library's native code is not loaded and Lean interprets the tactic;
since 10d-fix-3 the C functions that start the solver are only in that native code, and the interpreter's first call
of one aborted Lean ("Could not find native implementation of external declaration"). Now, before it starts the solver,
the tactic asks `nativeCodeLoaded` (`spawnAvailable ()` evaluated by `evalConst`, which catches the interpreter's
exception) and, if the code is missing, ends the call with an error that says how to run it compiled.

This file runs compiled (`run_all.sh`): the check passes, and the testing-only `solve_by_sat.nativeMutant = "missing"`
gives the error before any solver is started, in the N search, with a fixed N, and in `solve_by_sat!`.
`Test/m10_native.sh` (in `run_all.sh`) runs `Test/M10NativeBare.lean` with a bare `lake env lean`: the real case, and
its mutation check (`nativeMutant = "skip"`: Lean aborts again).

Run: `lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so Test/M10Native.lean` (in `run_all.sh`) —
success means no errors.
-/
import SolveBySat
import Test.Pin

pin_option solve_by_sat.iffEq true
pin_option solve_by_sat.rewrite true
pin_option solve_by_sat.eqTrans true
pin_option solve_by_sat.rewriteTrim true
pin_option solve_by_sat.rewriteLiberal false
pin_option solve_by_sat.rewriteMiddle false
pin_option solve_by_sat.cases true
pin_option solve_by_sat.induction false
pin_option solve_by_sat.inductionProofFields false
pin_option solve_by_sat.inductionUsing ""
pin_option solve_by_sat.byCases false
pin_option solve_by_sat.byContra false
pin_option solve_by_sat.maxNodes 10
pin_option solve_by_sat.timeout 60
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest false

open Lean Meta Elab Tactic SolveBySat

/-! ### 1. Compiled, the native code is loaded -/

/-- info: native code loaded: true -/
#guard_msgs in
run_meta do
  logInfo m!"native code loaded: {(← nativeCodeLoaded) matches .ok _}"

/-- Run `t`; log its error, if any, and the solvers started (`solverStarts`). -/
elab "check_native " t:tactic : tactic => do
  solverStarts.set #[]
  let s ← saveState
  try
    evalTactic t
    logInfo m!"proved; solvers started: {(← solverStarts.get).size}"
  catch e =>
    s.restore
    logInfo m!"error: {e.toMessageData}\nsolvers started: {(← solverStarts.get).size}"
    admitGoal (← getMainGoal)

/-- info: proved; solvers started: 3 -/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  check_native solve_by_sat

/-! ### 2. With `nativeMutant = "missing"`: the error, and no solver started -/

/--
info: error: solve_by_sat: the tactic's native code is not loaded, so it cannot start the SAT solver. This happens with a bare `lake env lean FILE`, which runs the tactic in Lean's interpreter. Run the file in the editor, with `lake build`, or with `lake lean FILE`.
(Lean's message: (testing only: solve_by_sat.nativeMutant))
solvers started: 0
-/
#guard_msgs (info, drop warning) in
set_option solve_by_sat.nativeMutant "missing" in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  check_native solve_by_sat

/--
info: error: solve_by_sat: the tactic's native code is not loaded, so it cannot start the SAT solver. This happens with a bare `lake env lean FILE`, which runs the tactic in Lean's interpreter. Run the file in the editor, with `lake build`, or with `lake lean FILE`.
(Lean's message: (testing only: solve_by_sat.nativeMutant))
solvers started: 0
-/
#guard_msgs (info, drop warning) in
set_option solve_by_sat.nativeMutant "missing" in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  check_native solve_by_sat (nodes := 3)

-- in `solve_by_sat!`, as other errors while solving, the error in phase 1 gives way to phase 2, which ends the same way
/--
info: error: solve_by_sat!: no proof in either phase.
phase 1 (the call as given): solve_by_sat: the tactic's native code is not loaded, so it cannot start the SAT solver. This happens with a bare `lake env lean FILE`, which runs the tactic in Lean's interpreter. Run the file in the editor, with `lake build`, or with `lake lean FILE`.
(Lean's message: (testing only: solve_by_sat.nativeMutant))
phase 2 (with rewrite := middle and cases := induction): solve_by_sat: the tactic's native code is not loaded, so it cannot start the SAT solver. This happens with a bare `lake env lean FILE`, which runs the tactic in Lean's interpreter. Run the file in the editor, with `lake build`, or with `lake lean FILE`.
(Lean's message: (testing only: solve_by_sat.nativeMutant))
solvers started: 0
-/
#guard_msgs (info, drop warning) in
set_option solve_by_sat.nativeMutant "missing" in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  check_native solve_by_sat!

-- `skip` (the mutation check's setting) changes nothing here: the code is loaded
/-- info: proved; solvers started: 3 -/
#guard_msgs in
set_option solve_by_sat.nativeMutant "skip" in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  check_native solve_by_sat
