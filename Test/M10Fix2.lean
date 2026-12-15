/-
Milestone 10, 10d-fix-2 (M10_PLAN 7.6.4): findings 3 and 5.

1. **An error while solving** (decision 1.2): an error while writing the SAT problem, starting the solver or reading its
   answer ends the call with a message that names N and the stage and says what to do, followed by the summary. The
   error is injected with the testing-only `solve_by_sat.solveErrorMutant` (`write`, `start`, `read`), in both tactics;
   in `solve_by_sat!` an error in phase 1 gives way to phase 2, as other failures do. A solver path that cannot be
   started (`runSolverStaged` with a path that does not exist) is reported at the stage `starting the SAT solver`. (The
   tactic with such a path, through `SOLVE_BY_SAT_SOLVER`, is `Test/M10Fix2Solver.lean`.)
2. **The pinned call leaves out an empty list** (decision 3), in both tactics: the pinned call of a goal proved from
   its hypotheses alone is `solve_by_sat (nodes := k)`, which re-elaborates and closes its goal, bare and with options.

Run: `lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so Test/M10Fix2.lean` — success means no errors.
-/
import SolveBySat
import Test.Pin
import Test.M10Util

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
pin_option solve_by_sat.timeout 30
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest true

namespace M10Fix2

open Lean Elab Command SolveBySat SolveBySat.M10

/-! ### 1. An error while solving: the message names N and the stage, and the summary follows -/

/--
error: solve_by_sat: an error at N = 3 while starting the SAT solver: injected error (testing only: solve_by_sat.solveErrorMutant)
The call stopped there. What to do: split the goal into smaller steps with `have`, give a smaller N (`(nodes := N)` or `(maxNodes := k)`), or use fewer lemmas or options; see "An error while solving" in the README's Troubleshooting.
solve_by_sat: summary (N = 3 given, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 3: 183 variables, 883 clauses, _ s, an error while starting the SAT solver
  total _ s
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.feedback true in
set_option solve_by_sat.solveErrorMutant "start" in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat (nodes := 3)

-- the other two stages, in the N search (the error at the first N tried ends the call)
/--
error: solve_by_sat: an error at N = 1 while writing the SAT problem: injected error (testing only: solve_by_sat.solveErrorMutant)
The call stopped there. What to do: split the goal into smaller steps with `have`, give a smaller N (`(nodes := N)` or `(maxNodes := k)`), or use fewer lemmas or options; see "An error while solving" in the README's Troubleshooting.
solve_by_sat: summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, an error while writing the SAT problem
  total _ s
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.feedback true in
set_option solve_by_sat.solveErrorMutant "write" in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat

/--
error: solve_by_sat: an error at N = 1 while reading the SAT solver's answer: injected error (testing only: solve_by_sat.solveErrorMutant)
The call stopped there. What to do: split the goal into smaller steps with `have`, give a smaller N (`(nodes := N)` or `(maxNodes := k)`), or use fewer lemmas or options; see "An error while solving" in the README's Troubleshooting.
solve_by_sat: summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, an error while reading the SAT solver's answer
  total _ s
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.feedback true in
set_option solve_by_sat.solveErrorMutant "read" in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat

-- feedback off: the message alone
/--
error: solve_by_sat: an error at N = 1 while starting the SAT solver: injected error (testing only: solve_by_sat.solveErrorMutant)
The call stopped there. What to do: split the goal into smaller steps with `have`, give a smaller N (`(nodes := N)` or `(maxNodes := k)`), or use fewer lemmas or options; see "An error while solving" in the README's Troubleshooting.
-/
#guard_msgs in
set_option solve_by_sat.solveErrorMutant "start" in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat

-- `solve_by_sat!`: the error in phase 1 gives way to phase 2 (where the injected error happens again)
/--
error: solve_by_sat!: no proof in either phase.
phase 1 (the call as given): solve_by_sat: an error at N = 1 while starting the SAT solver: injected error (testing only: solve_by_sat.solveErrorMutant)
The call stopped there. What to do: split the goal into smaller steps with `have`, give a smaller N (`(nodes := N)` or `(maxNodes := k)`), or use fewer lemmas or options; see "An error while solving" in the README's Troubleshooting.
phase 2 (with rewrite := middle and cases := induction): solve_by_sat: an error at N = 1 while starting the SAT solver: injected error (testing only: solve_by_sat.solveErrorMutant)
The call stopped there. What to do: split the goal into smaller steps with `have`, give a smaller N (`(nodes := N)` or `(maxNodes := k)`), or use fewer lemmas or options; see "An error while solving" in the README's Troubleshooting.
-/
#guard_msgs in
set_option solve_by_sat.solveErrorMutant "start" in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat!

-- a path that cannot be started: `posix_spawn` fails (since 10d-fix-3; before, Lean's `fork` succeeded and the child's
-- `execvp` failed with exit status 255), with Lean's message for that case
/-- info: error at stage: starting the SAT solver: could not execute external process '/nonexistent/cadical' -/
#guard_msgs in
#eval show IO Unit from do
  match ← runSolverStaged (phpCNF 3) none none (some "/nonexistent/cadical") with
  | .error (stage, msg) => IO.println s!"error at stage: {stage}: {msg}"
  | .ok _ => IO.println "FAIL: an answer"

/-! ### 2. The pinned call leaves out an empty list, in both tactics, and re-elaborates -/

/--
info: Try these:
  [apply] solve_by_sat (nodes := 3)
  [apply] exact h₂ (h₁ p)
-/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat

/--
info: Try these:
  [apply] solve_by_sat (nodes := 3)
  [apply] exact h₂ (h₁ p)
solve_by_sat!: the proof was found in phase 1 (the call as given)
-/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat! (maxNodes := 5)

-- the pinned calls, pasted: bare, and with an option
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat (nodes := 3)

example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat (nodes := 3) (timeout := 20)

example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat! (nodes := 3)

end M10Fix2
