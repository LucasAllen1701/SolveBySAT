/-
Milestone 10, 10d-fix-4: the mutation check of `Test/M10NativeBare.lean`, run by `Test/m10_native.sh` with a bare
`lake env lean`. With the testing-only `solve_by_sat.nativeMutant = "skip"` the check is left out, and Lean aborts at
the first start of the solver, as it did before 10d-fix-4: the script expects that abort.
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

set_option solve_by_sat.nativeMutant "skip" in
example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat [Nat.le_trans]
