/-
Milestone 10, stage 10a (M10_PLAN 2.7): `(classical := true)`.

A shorthand that turns on `byCases` and `byContra` (unless the call sets them), in `solve_by_sat` and `solve_by_sat!`,
also as `set_option solve_by_sat.classical true`. The proof may then depend on `Classical.choice` (`#print axioms`), and
the summary says so.

Run: `lake env lean Test/M10Classical.lean` — success means no errors.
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
pin_option solve_by_sat.timeout 60
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest false

set_option maxHeartbeats 0

/-! ### Without it, no proof; with it, a classical proof -/

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (A : Prop) (h : ¬¬A) : A := by
  solve_by_sat [] (maxNodes := 5)

theorem m10_dne (A : Prop) (h : ¬¬A) : A := by
  solve_by_sat [] (maxNodes := 5) (classical := true)

/-- info: 'm10_dne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m10_dne

theorem m10_em (p : Prop) : p ∨ ¬p := by
  solve_by_sat [] (maxNodes := 5) (classical := true)

/-- info: 'm10_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m10_em

/-! ### As an option -/

set_option solve_by_sat.classical true in
theorem m10_dne' (A : Prop) (h : ¬¬A) : A := by
  solve_by_sat [] (maxNodes := 5)

/-! ### The call's own `classical` group wins over the setting (10d-fix-2, M10_PLAN 7.6.2): without `byContra` and
`byCases`, no proof -/

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
set_option solve_by_sat.classical true in
example (A : Prop) (h : ¬¬A) : A := by
  solve_by_sat [] (maxNodes := 5) (classical := false)

-- `byContra` alone (byCases off) proves it
set_option solve_by_sat.classical true in
example (A : Prop) (h : ¬¬A) : A := by
  solve_by_sat [] (maxNodes := 5) (classical := byContra)

/-! ### The summary says the proof may use `Classical.choice` -/

/--
info: solve_by_sat: summary (N search up to maxNodes = 5, time limit 60 s):
  compiled in _ s: 15 goal positions, 30 clauses
  N = 1: 245 variables, 582 clauses, _ s, proof with 1 nodes
  classical: byCases or byContra is on, so the proof may depend on `Classical.choice`
  total _ s
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.feedback true in
example (p : Prop) : p ∨ ¬p := by
  solve_by_sat [] (maxNodes := 5) (classical := true)

/-! ### In `solve_by_sat!`, in both phases -/

/-- info: solve_by_sat!: the proof was found in phase 1 (the call as given) -/
#guard_msgs in
example (A : Prop) (h : ¬¬A) : A := by
  solve_by_sat! [] (maxNodes := 5) (classical := true)

/-! ### Constructive by default: the defaults prove a goal without `Classical.choice` -/

theorem m10_constructive (P Q : Prop) (hp : P) (hq : Q) : P ∧ Q := by
  solve_by_sat []

/-- info: 'm10_constructive' does not depend on any axioms -/
#guard_msgs in
#print axioms m10_constructive
