/-
Milestone 10, 10d-fix-2 (M10_PLAN 7.6.4, decision 1.2): a solver that cannot be started, in both tactics.

Run with a solver path that does not exist:
`SOLVE_BY_SAT_SOLVER=/nonexistent/cadical lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so Test/M10Fix2Solver.lean`
(in `run_all.sh`) — success means no errors.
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
pin_option solve_by_sat.feedback true
pin_option solve_by_sat.suggest true

/--
error: solve_by_sat: an error at N = 1 while starting the SAT solver: could not execute external process '/nonexistent/cadical'
The call stopped there. What to do: split the goal into smaller steps with `have`, give a smaller N (`(nodes := N)` or `(maxNodes := k)`), or use fewer lemmas or options; see "An error while solving" in the README's Troubleshooting.
solve_by_sat: summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, an error while starting the SAT solver
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat

/--
error: solve_by_sat!: no proof in either phase.
phase 1 (the call as given): solve_by_sat: an error at N = 1 while starting the SAT solver: could not execute external process '/nonexistent/cadical'
The call stopped there. What to do: split the goal into smaller steps with `have`, give a smaller N (`(nodes := N)` or `(maxNodes := k)`), or use fewer lemmas or options; see "An error while solving" in the README's Troubleshooting.
solve_by_sat! phase 1 (the call as given): summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, an error while starting the SAT solver
  total _ s
phase 2 (with rewriteMiddle, induction and its proof fields): solve_by_sat: an error at N = 1 while starting the SAT solver: could not execute external process '/nonexistent/cadical'
The call stopped there. What to do: split the goal into smaller steps with `have`, give a smaller N (`(nodes := N)` or `(maxNodes := k)`), or use fewer lemmas or options; see "An error while solving" in the README's Troubleshooting.
solve_by_sat! phase 2 (with rewriteMiddle, induction and its proof fields): summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, an error while starting the SAT solver
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat!
