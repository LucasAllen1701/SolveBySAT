/-
Milestone 10, stage 10a (M10_PLAN 2.2): the time limit.

`timeout` (seconds, for the whole call; 0: none) bounds the search; the SAT solver gets the time left. When the limit is
reached, the call stops with "no proof with at most k nodes; stopped at N = k + 1 after T s" and says how to allow more
time. Each phase of `solve_by_sat!` has the full limit.

So that no result depends on the machine's speed, this file runs with the test solver `Test/m10_slow_solver.py`
(`run_all.sh`): a CNF of more than 1000 clauses never gets an answer, a smaller one is solved by CaDiCaL. CNF sizes do
not depend on the machine, so where each call stops does not either.

Run: `SOLVE_BY_SAT_SOLVER=Test/m10_slow_solver.py SOLVE_BY_SAT_SLOW_ABOVE=1000 lake env lean Test/M10Timeout.lean`
— success means no errors.
-/
import SolveBySat
import Test.Pin
import Test.M10Util

-- The milestone 9 options at their defaults (M9_PLAN 6.14) and the milestone 10 options, each set explicitly
-- (`Test/Pin.lean`): the time limit is explicit, so that no result depends on the machine's speed.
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
pin_option solve_by_sat.timeout 2
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback true
pin_option solve_by_sat.suggest false

open Lean SolveBySat SolveBySat.M10

#eval show IO Unit from do
  unless ← slowSolverSet do
    throw <| IO.userError "run this file with SOLVE_BY_SAT_SOLVER=Test/m10_slow_solver.py SOLVE_BY_SAT_SLOW_ABOVE=1000"

/-! ### The search stops at the limit: N < 5 excluded by the bounds, N = 5 (4.2k clauses) never answered -/

/--
error: solve_by_sat: no proof with at most 4 nodes; stopped at N = 5 after _ s
The time limit of 2 s was reached: allow more time with `(timeout := s)` in the call or `set_option solve_by_sat.timeout s` (0: no limit).
solve_by_sat: summary (N search up to maxNodes = 10, time limit 2 s):
  compiled in _ s: 6 goal positions, 6 clauses
  N < 5: no proof (node bounds: every proof has at least 5 nodes)
  N = 5: 661 variables, 4.2k clauses, _ s, stopped by the time limit
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : P ∧ Q ∧ R := by
  solve_by_sat []

-- no solver is left behind
#eval show IO Unit from do
  if ← pidAlive (← lastSolverPid.get) then throw <| IO.userError "the solver is still running"

-- `(timeout := s)` in the call
/--
error: solve_by_sat: no proof with at most 4 nodes; stopped at N = 5 after _ s
The time limit of 1 s was reached: allow more time with `(timeout := s)` in the call or `set_option solve_by_sat.timeout s` (0: no limit).
solve_by_sat: summary (N search up to maxNodes = 10, time limit 1 s):
  compiled in _ s: 6 goal positions, 6 clauses
  N < 5: no proof (node bounds: every proof has at least 5 nodes)
  N = 5: 661 variables, 4.2k clauses, _ s, stopped by the time limit
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : P ∧ Q ∧ R := by
  solve_by_sat [] (timeout := 1)

/-! ### The search answers smaller N, then stops: N = 1 to 3 (≤ 883 clauses) answered, N = 4 (1.6k) not -/

/--
error: solve_by_sat: no proof with at most 2 nodes; stopped at N = 3 after _ s
The time limit of 2 s was reached: allow more time with `(timeout := s)` in the call or `set_option solve_by_sat.timeout s` (0: no limit).
solve_by_sat: summary (N search up to maxNodes = 10, time limit 2 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 40 variables, 62 clauses, _ s, no proof
  N = 2: 127 variables, 443 clauses, _ s, no proof
  N = 3: 228 variables, 1.2k clauses, _ s, stopped by the time limit
  total _ s
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.cases false in
example (P Q R S : Prop) (h₁ : P → Q) (h₂ : Q → R) (h₃ : R → S) (p : P) : S := by
  solve_by_sat []

/-! ### With `(nodes := N)` -/

/--
error: solve_by_sat: stopped at N = 5 after _ s, before the solver answered
The time limit of 2 s was reached: allow more time with `(timeout := s)` in the call or `set_option solve_by_sat.timeout s` (0: no limit).
solve_by_sat: summary (N = 5 given, time limit 2 s):
  compiled in _ s: 6 goal positions, 6 clauses
  N = 5: 661 variables, 4.2k clauses, _ s, stopped by the time limit
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : P ∧ Q ∧ R := by
  solve_by_sat [] (nodes := 5)

/-! ### 0: no limit (a CNF the solver answers) -/

/--
info: solve_by_sat: summary (N = 3 given, no time limit):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 3: 183 variables, 883 clauses, _ s, proof with 3 nodes
  N = 3 was given: the proof is not minimised
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat [] (nodes := 3) (timeout := 0)

/-! ### `solve_by_sat!`: each phase has the full limit -/

/--
error: solve_by_sat!: no proof in either phase.
phase 1 (the call as given): solve_by_sat: no proof with at most 4 nodes; stopped at N = 5 after _ s
The time limit of 1 s was reached: allow more time with `(timeout := s)` in the call or `set_option solve_by_sat.timeout s` (0: no limit).
solve_by_sat! phase 1 (the call as given): summary (N search up to maxNodes = 10, time limit 1 s):
  compiled in _ s: 6 goal positions, 6 clauses
  N < 5: no proof (node bounds: every proof has at least 5 nodes)
  N = 5: 661 variables, 4.2k clauses, _ s, stopped by the time limit
  total _ s
phase 2 (with rewriteMiddle, induction and its proof fields): solve_by_sat: no proof with at most 4 nodes; stopped at N = 5 after _ s
The time limit of 1 s was reached: allow more time with `(timeout := s)` in the call or `set_option solve_by_sat.timeout s` (0: no limit).
solve_by_sat! phase 2 (with rewriteMiddle, induction and its proof fields): summary (N search up to maxNodes = 10, time limit 1 s):
  compiled in _ s: 6 goal positions, 6 clauses
  N < 5: no proof (node bounds: every proof has at least 5 nodes)
  N = 5: 661 variables, 4.2k clauses, _ s, stopped by the time limit
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : P ∧ Q ∧ R := by
  solve_by_sat! [] (timeout := 1)

#eval show IO Unit from do
  if ← pidAlive (← lastSolverPid.get) then throw <| IO.userError "the solver is still running"
