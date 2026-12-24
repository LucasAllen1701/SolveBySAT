/-
Milestone 10, 10d-fix (M10_PLAN 7.5, decision 3.4): a solver's `c UNKNOWN` answer with exit status 0 (CaDiCaL 2.1.2 at
its own `-t` limit) is the time limit, not an error. The fake solver `Test/m10_unknown_solver.py` gives that answer at
once, so the call ends with the time limit message.

Run: `SOLVE_BY_SAT_SOLVER=Test/m10_unknown_solver.py lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so
Test/M10Unknown.lean` — success means no errors.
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
pin_option solve_by_sat.suggest false

open SolveBySat

#eval show IO Unit from do
  unless ((← IO.getEnv "SOLVE_BY_SAT_SOLVER").getD "").endsWith "m10_unknown_solver.py" do
    throw <| IO.userError "run this file with SOLVE_BY_SAT_SOLVER=Test/m10_unknown_solver.py"

-- runSolverWith: the answer is the time limit
/-- info: timeout -/
#guard_msgs in
#eval show IO Unit from do
  let r ← runSolverWith (SolveBySat.M10.phpCNF 3) (some ((← IO.monoMsNow) + 30000))
  IO.println (match r with | .timeout => "timeout" | .cancelled => "cancelled" | .sat _ => "sat" | .unsat => "unsat")

-- the call: the time limit message
/--
error: solve_by_sat: stopped at N = 2 after _ s, before the solver answered
The time limit of 30 s was reached: allow more time with `(timeout := s)` in the call or `set_option solve_by_sat.timeout s` (0: no limit).
-/
#guard_msgs in
#norm_msgs in
example (P Q : Prop) (p : P) (h : P → Q) : Q := by
  solve_by_sat [] (nodes := 2)
