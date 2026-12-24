/-
Milestone 9c-2 (M9_PLAN 6.10): listed induction principles and types with proof fields, through the tactic.

With `induction`, `(inductionUsing := [p₁, …])` lists principles: each that passes 6.10's shape test gives one rule
on every candidate binder whose type unifies with its motive's domain; `(inductionProofFields := true)` lets the
candidate test accept types whose fields are data or propositions (`Fin`, `Subtype`, `Vector`), a propositional field
becoming a case hypothesis of its case child. Each test of 6.10 is proved at its least N (with the bounds model check),
fails with the no-proof message at N − 1, and fails at N without the option it needs (`inductionUsing` empty, or
`inductionProofFields := false` explicitly, so that the file also passes with the options set on the command line).
The rejection test checks `verbose`'s reason. The mutation checks of 6.10 at the level of the tactic (testing option
`solve_by_sat.inductionUsingMutant`) each give a decoder rejection or lose the proof; the differential test
`test_m9c2diff` checks all four on random forests.

Run: `lake env lean Test/M9c2Lean.lean` — success means no errors.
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

#guard (SolveBySat.CompileOptions.inductionUsing {}).isEmpty
-- M9_PLAN 6.14: unset by default, following `induction` (off by default)
#guard (SolveBySat.CompileOptions.inductionProofFields {}).isNone
#guard !(SolveBySat.CompileOptions.proofFields {})
#guard SolveBySat.solve_by_sat.inductionUsing.defValue == ""
#guard !SolveBySat.solve_by_sat.inductionProofFields.defValue
#guard SolveBySat.solve_by_sat.inductionUsingMutant.defValue == ""

namespace M9c2Lean

/-- A structure with one data field, and an `inductionOn`-shaped principle through a definition (not its
constructor). -/
structure Box where
  val : Nat

def Box.of (n : Nat) : Box := ⟨n⟩

theorem Box.inductionOn {motive : Box → Prop} (b : Box) (h : ∀ n, motive (Box.of n)) : motive b := by
  cases b with
  | mk n => exact h n

/-- A principle of `Nat.le_induction`'s shape (which is not in core on 4.36.0): its motive takes two arguments. -/
theorem le_ind {m : Nat} {motive : (n : Nat) → m ≤ n → Prop} (base : motive m (Nat.le_refl m))
    (succ : ∀ n (h : m ≤ n), motive n h → motive (n + 1) (Nat.le_succ_of_le h)) : ∀ n (h : m ≤ n), motive n h := by
  intro n h
  induction h with
  | refl => exact base
  | step h ih => exact succ _ h ih

/-- A structure with two data fields and a proof field that mentions both (for the mutation `wrongField`). -/
structure Pair where
  a : Nat
  b : Nat
  h : a ≤ b

section induction9c2
set_option solve_by_sat.checkBounds true
set_option maxHeartbeats 0

-- `∀ n, P n` from the strong step, with `Nat.strongRecOn` listed
theorem m9c2_strong (P : Nat → Prop) (hs : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "Nat.strongRecOn" in solve_by_sat [] (nodes := 4)

-- the strong hypothesis at a value other than `n - 1` (at `f n`, below `n` when `0 < n`)
theorem m9c2_strong_fun (P : Nat → Prop) (f : Nat → Nat) (hf : ∀ n, 0 < n → f n < n)
    (hs : ∀ n, (0 < n → P (f n)) → P n) : ∀ n, P n := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "Nat.strongRecOn" in solve_by_sat [] (nodes := 5)

-- an `inductionOn`-shaped principle on a structure of this file: its case term is `Box.of n`, not the constructor
theorem m9c2_box (P : Box → Prop) (h : ∀ n, P (Box.of n)) : ∀ b, P b := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "M9c2Lean.Box.inductionOn" in solve_by_sat [] (nodes := 2)

-- `Fin`: the case hypothesis `isLt` proves `hq`'s premise
theorem m9c2_fin (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 3)

-- `Subtype`: the case hypothesis `property`
theorem m9c2_subtype (p : Nat → Prop) (Q : Subtype p → Prop) (hq : ∀ (x : Nat) (h : p x), Q ⟨x, h⟩) :
    ∀ s, Q s := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 3)

-- `Vector`: rewriting `P n` to `P toArray.size` with the case hypothesis `size_toArray`
theorem m9c2_vector (α : Type) (n : Nat) (P : Nat → Prop) (hp : ∀ a : Array α, P a.size) :
    ∀ _ : Vector α n, P n := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 5)

-- the terms
/--
info: theorem M9c2Lean.m9c2_strong : ∀ (P : Nat → Prop), (∀ (n : Nat), (∀ (m : Nat), m < n → P m) → P n) → ∀ (n : Nat), P n :=
fun P hs n => Nat.strongRecOn n fun n a => hs n fun m a_1 => a m a_1
-/
#guard_msgs in
#print m9c2_strong

/--
info: theorem M9c2Lean.m9c2_fin : ∀ (n : Nat) (Q : Fin n → Prop), (∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) → ∀ (i : Fin n), Q i :=
fun n Q hq i => Fin.casesOn i fun val isLt => hq val isLt
-/
#guard_msgs in
#print m9c2_fin

/-! ### Minimality: no proof at N − 1 -/

/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Prop) (hs : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "Nat.strongRecOn" in solve_by_sat [] (nodes := 3)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Prop) (f : Nat → Nat) (hf : ∀ n, 0 < n → f n < n) (hs : ∀ n, (0 < n → P (f n)) → P n) :
    ∀ n, P n := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "Nat.strongRecOn" in solve_by_sat [] (nodes := 4)

/-- error: solve_by_sat: no proof with at most 1 nodes exists in the class -/
#guard_msgs in
example (P : Box → Prop) (h : ∀ n, P (Box.of n)) : ∀ b, P b := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "M9c2Lean.Box.inductionOn" in solve_by_sat [] (nodes := 1)

/-- error: solve_by_sat: no proof with at most 2 nodes exists in the class -/
#guard_msgs in
example (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 2)

/-- error: solve_by_sat: no proof with at most 2 nodes exists in the class -/
#guard_msgs in
example (p : Nat → Prop) (Q : Subtype p → Prop) (hq : ∀ (x : Nat) (h : p x), Q ⟨x, h⟩) : ∀ s, Q s := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 2)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (α : Type) (n : Nat) (P : Nat → Prop) (hp : ∀ a : Array α, P a.size) : ∀ _ : Vector α n, P n := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 4)

/-! ### Without the option each needs: no proof at the same N -/

-- without the strong principle (9c's `Nat.recAux` alone): its zero case needs `∀ m, m < 0 → P m`, its step `P m`
-- for every `m < k + 1`
/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Prop) (hs : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 4)

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Prop) (f : Nat → Nat) (hf : ∀ n, 0 < n → f n < n) (hs : ∀ n, (0 < n → P (f n)) → P n) :
    ∀ n, P n := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 5)

-- 9c's case analysis on `Box` gives `Box.mk n`, which `h` (about `Box.of n`) does not match
/-- error: solve_by_sat: no proof with at most 2 nodes exists in the class -/
#guard_msgs in
example (P : Box → Prop) (h : ∀ n, P (Box.of n)) : ∀ b, P b := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 2)

/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
example (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields false in solve_by_sat [] (nodes := 3)

/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
example (p : Nat → Prop) (Q : Subtype p → Prop) (hq : ∀ (x : Nat) (h : p x), Q ⟨x, h⟩) : ∀ s, Q s := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields false in solve_by_sat [] (nodes := 3)

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (α : Type) (n : Nat) (P : Nat → Prop) (hp : ∀ a : Array α, P a.size) : ∀ _ : Vector α n, P n := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields false in solve_by_sat [] (nodes := 5)

/-! ### Rejection: a principle whose motive takes two arguments, and `verbose`'s reason -/

/--
info: solve_by_sat: induction: the principle Nat.mod.inductionOn is rejected: the motive takes 2 arguments, not one
---
info: solve_by_sat: induction: the principle M9c2Lean.le_ind is rejected: the motive takes 2 arguments, not one
---
info: solve_by_sat: induction: 1 rules (Nat.recAux.n)
---
info: solve_by_sat: induction: principles rejected: Nat.mod.inductionOn: the motive takes 2 arguments, not one; M9c2Lean.le_ind: the motive takes 2 arguments, not one
---
error: solve_by_sat: no proof with at most 3 nodes exists in the class
-/
#guard_msgs in
set_option solve_by_sat.verbose true in
example (P : Nat → Prop) (h0 : P 0) : ∀ n, P n := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "Nat.mod.inductionOn,M9c2Lean.le_ind" in solve_by_sat [] (nodes := 3)

/-! ### Mutation checks (6.10) at the level of the tactic: a decoder rejection, or the proof lost -/

-- `ihPrem`: the strong hypothesis without its premise `m < n` is `∀ m, P m`, which the decoder rejects
/--
error: solve_by_sat: decoder failed on a satisfiable CNF (bug).
skeleton: fun P#0 n#1 hs => Nat.strongRecOn.n(fun n#8 ih.n.1.1 => ih.n.1.1)
error: node 1: the head ?m < n✝ → P✝ ?m of ih.n.1.1 does not unify with the target P✝ n✝
-/
#guard_msgs in
set_option solve_by_sat.inductionUsingMutant "ihPrem" in
example (P : Nat → Prop) (hs : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "Nat.strongRecOn" in solve_by_sat [] (nodes := 4)

-- `dropField`: without `isLt` the proof is lost
/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
set_option solve_by_sat.inductionUsingMutant "dropField" in
example (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 6)

-- `wrongField`: `Pair`'s case hypothesis `a ≤ b` compiled as `b ≤ a`; the proof at 3 is lost
theorem m9c2_pair (Q : Pair → Prop) (hq : ∀ (x y : Nat) (h : y ≤ x), Q ⟨y, x, h⟩) : ∀ p, Q p := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 3)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
set_option solve_by_sat.inductionUsingMutant "wrongField" in
example (Q : Pair → Prop) (hq : ∀ (x y : Nat) (h : y ≤ x), Q ⟨y, x, h⟩) : ∀ p, Q p := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 4)

-- `params`: `Fin.induction` on `j : Fin (b + 1)` with its parameter unified with `i`'s type `Fin (a + 1)`; the proof
-- at 4 is lost
theorem m9c2_fin_two (a b : Nat) (P : Fin (a + 1) → Fin (b + 1) → Prop) (h0 : ∀ i, P i 0)
    (hs : ∀ i (j : Fin b), P i j.castSucc → P i j.succ) : ∀ i j, P i j := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "Fin.induction" in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 4)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
set_option solve_by_sat.inductionUsingMutant "params" in
example (a b : Nat) (P : Fin (a + 1) → Fin (b + 1) → Prop) (h0 : ∀ i, P i 0)
    (hs : ∀ i (j : Fin b), P i j.castSucc → P i j.succ) : ∀ i j, P i j := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "Fin.induction" in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 4)

end induction9c2

end M9c2Lean
