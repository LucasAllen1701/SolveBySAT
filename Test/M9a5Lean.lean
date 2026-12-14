/-
Milestone 9a-5 (M9_PLAN 6.7, step 2): the middle variant of selection through the tactic.

Two of the five goals that only the liberal variant proved in 9b-m (`MathBench.list_mem_singleton`, N = 4, and
`MathBench.order_ge_or_lt_of_le`, N = 8; their H and options as in 9b-m's `lib_B`: `iffEq`, `rewrite`, `cases`)
are proved with `rewriteMiddle`, in the version `typed` (pinned with the testing option
`solve_by_sat.rewriteMiddleVersion`) and in the version `rewriteMiddle` uses by default (`Rules.Middle.chosen`).
Each is a `theorem`, so the kernel checks the proof. With `rewriteMiddle` off (strict selection) the same call
finds no proof at the same N. The options are pinned in each call, so that the file gives the same result when a
Lean-suite script sets them from the command line.

Not in the shared Lean suite (each N = 8 call takes minutes): run by `run_all.sh` on its own.
Run: `lake env lean Test/M9a5Lean.lean` — success means no errors.
-/
import SolveBySat
import Test.Pin

-- The milestone 9 options this file was written for (M9_PLAN 6.14, the defaults stage; `Test/Pin.lean`): each is
-- set unless `-D` sets it, so the Lean suites of `run_all.sh` still switch them.
pin_option solve_by_sat.iffEq false
pin_option solve_by_sat.rewrite false
pin_option solve_by_sat.eqTrans true
pin_option solve_by_sat.rewriteTrim true
pin_option solve_by_sat.rewriteLiberal false
pin_option solve_by_sat.rewriteMiddle false
pin_option solve_by_sat.cases false
pin_option solve_by_sat.induction false
pin_option solve_by_sat.inductionProofFields false
pin_option solve_by_sat.inductionUsing ""
pin_option solve_by_sat.byCases false
pin_option solve_by_sat.byContra false
-- The milestone 10 options (M10_PLAN 2; `Test/Pin.lean`): no time limit, no feedback and no suggestions, as the file
-- was written.
pin_option solve_by_sat.maxNodes 10
pin_option solve_by_sat.timeout 0
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest false

set_option maxHeartbeats 0

-- the option is off by default (M9_PLAN 6.7, decision 5)
#guard !(SolveBySat.CompileOptions.rewriteMiddle {})
#guard !SolveBySat.solve_by_sat.rewriteMiddle.defValue

namespace middle9a5

set_option solve_by_sat.rewriteMiddleVersion "typed" in
theorem list_mem_singleton_typed {α : Type} (P : α → Prop) (a b : α) : a ∈ [b] → P b → P a := by
  set_option solve_by_sat.iffEq true in set_option solve_by_sat.rewrite true in set_option solve_by_sat.rewriteMiddle true in set_option solve_by_sat.cases true in solve_by_sat [List.mem_singleton] (nodes := 4)

/--
info: theorem middle9a5.list_mem_singleton_typed : ∀ {α : Type} (P : α → Prop) (a b : α), a ∈ [b] → P b → P a :=
fun {α} P a b a_1 a_2 => (fun a b h hp => Eq.mpr (congrArg (fun y => P y) h) hp) a b (List.mem_singleton.mp a_1) a_2
-/
#guard_msgs in
#print list_mem_singleton_typed

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example {α : Type} (P : α → Prop) (a b : α) : a ∈ [b] → P b → P a := by
  set_option solve_by_sat.iffEq true in set_option solve_by_sat.rewrite true in set_option solve_by_sat.rewriteMiddle false in set_option solve_by_sat.cases true in solve_by_sat [List.mem_singleton] (nodes := 4)

set_option solve_by_sat.rewriteMiddleVersion "typed" in
theorem order_ge_or_lt_of_le_typed (a b : Nat) : a ≤ b → b ≤ a ∨ a < b := by
  set_option solve_by_sat.iffEq true in set_option solve_by_sat.rewrite true in set_option solve_by_sat.rewriteMiddle true in set_option solve_by_sat.cases true in solve_by_sat [Nat.eq_or_lt_of_le, Nat.le_refl] (nodes := 8)

/--
info: theorem middle9a5.order_ge_or_lt_of_le_typed : ∀ (a b : Nat), a ≤ b → b ≤ a ∨ a < b :=
fun a b a_1 =>
  Or.elim (Nat.eq_or_lt_of_le a_1)
    (fun x => Or.inl ((fun a b x0 h hp => Eq.mpr (congrArg (fun y => x0 ≤ y) h) hp) a b b x (Nat.le_refl b))) fun x =>
    Or.inr x
-/
#guard_msgs in
#print order_ge_or_lt_of_le_typed

/-- error: solve_by_sat: no proof with at most 8 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) : a ≤ b → b ≤ a ∨ a < b := by
  set_option solve_by_sat.iffEq true in set_option solve_by_sat.rewrite true in set_option solve_by_sat.rewriteMiddle false in set_option solve_by_sat.cases true in solve_by_sat [Nat.eq_or_lt_of_le, Nat.le_refl] (nodes := 8)

end middle9a5
