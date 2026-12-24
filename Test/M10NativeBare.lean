/-
Milestone 10, 10d-fix-4 (M10_PLAN 7.8.1, item 3): run by `Test/m10_native.sh` with a bare `lake env lean` (no
`--plugin`), so that the tactic is interpreted and its native code is not loaded. Each call ends with the error that
says how to run it compiled, before any solver is started, and Lean does not abort; success means no errors. (Run
compiled, the calls succeed and the guards fail.)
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

-- the README's quick start (the N search)
/--
error: solve_by_sat: the tactic's native code is not loaded, so it cannot start the SAT solver. This happens with a bare `lake env lean FILE`, which runs the tactic in Lean's interpreter. Run the file in the editor, with `lake build`, or with `lake lean FILE`.
(Lean's message: Could not find native implementation of external declaration 'SolveBySat.spawnAvailable' (symbols 'lp_SolveBySat_SolveBySat_spawnAvailable___boxed' or 'lp_SolveBySat_SolveBySat_spawnAvailable').)
-/
#guard_msgs in
example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat [Nat.le_trans]

-- a fixed N
/--
error: solve_by_sat: the tactic's native code is not loaded, so it cannot start the SAT solver. This happens with a bare `lake env lean FILE`, which runs the tactic in Lean's interpreter. Run the file in the editor, with `lake build`, or with `lake lean FILE`.
(Lean's message: Could not find native implementation of external declaration 'SolveBySat.spawnAvailable' (symbols 'lp_SolveBySat_SolveBySat_spawnAvailable___boxed' or 'lp_SolveBySat_SolveBySat_spawnAvailable').)
-/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat (nodes := 3)

-- the process survives: a later command runs
/-- info: still running -/
#guard_msgs in
#eval IO.println "still running"
