/-
Milestone 9c (M9_PLAN 6.8, amendment 6.9): family 2, case analysis and structural induction on data binders,
through the tactic.

With `induction` (the option `solve_by_sat.induction`, or `(induction := true)` last in the call), every binder of a
goal position whose type passes 6.9's candidate test gets one rule: structural induction if its type has a recursive
field, case analysis if it has none (with the eliminators Lean's own tactics use: a registered `induction_eliminator`
or `cases_eliminator`, else `T.rec` / `T.casesOn`). Each test of 6.8 is proved at its least N (with the bounds model
check), fails with the no-proof message at N − 1, and fails with the no-proof message with `induction` off
(`(induction := false)` explicitly, so that the file also passes with `-Dsolve_by_sat.induction=true`).

Run: `lake env lean Test/M9cLean.lean` — success means no errors.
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

#guard !(SolveBySat.CompileOptions.induction {})
#guard !SolveBySat.solve_by_sat.induction.defValue
#guard !SolveBySat.solve_by_sat.inductionRaw.defValue

namespace M9cLean

/-- A user-defined, non-indexed inductive type with two recursive fields. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → Tree → Tree

section induction9c
set_option solve_by_sat.checkBounds true
set_option maxHeartbeats 0

-- 6.8's test by case analysis, kept as written: on `Nat` it runs through the induction rule (6.9, fix 2)
theorem m9c_zero_or_succ : ∀ n : Nat, n = 0 ∨ ∃ k, n = k + 1 := by
  set_option solve_by_sat.induction true in solve_by_sat [Eq.refl] (nodes := 6)

-- `∀ n, P n` with the default eliminator (`Nat.rec` with the cases `0` and `n + 1`)
theorem m9c_nat_ind (P : Nat → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 4)

-- a generalised induction hypothesis: the step uses it at `m + 1`, a later binder
theorem m9c_gen (P : Nat → Nat → Prop) (h0 : ∀ m, P 0 m) (hs : ∀ k m, P k (m + 1) → P (k + 1) m) :
    ∀ n m, P n m := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 4)

-- with `rewrite`: the step needs a congruence on `· + 1`
theorem m9c_zero_add : ∀ n : Nat, 0 + n = n := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in solve_by_sat [Nat.add_zero, Nat.add_assoc] (nodes := 7)

-- `List`
theorem m9c_list (P : List Nat → Prop) (h0 : P []) (hs : ∀ a l, P l → P (a :: l)) : ∀ l, P l := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 4)

-- a user-defined type: two induction hypotheses in one case
theorem m9c_tree (P : Tree → Prop) (hl : P .leaf) (hn : ∀ l r, P l → P r → P (.node l r)) : ∀ t, P t := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 5)

-- nested induction on two binders
theorem m9c_nested (P : Nat → Nat → Prop) (h00 : P 0 0) (h0s : ∀ m, P 0 m → P 0 (m + 1))
    (hs : ∀ n m, P n m → P (n + 1) m) : ∀ n m, P n m := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 7)

-- 6.9: a type with no recursive field gets case analysis (`Bool.casesOn`)
theorem m9c_bool (P : Bool → Prop) (h0 : P false) (h1 : P true) : ∀ b, P b := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 3)

-- the terms
/--
info: theorem M9cLean.m9c_nat_ind : ∀ (P : Nat → Prop), P 0 → (∀ (k : Nat), P k → P (k + 1)) → ∀ (n : Nat), P n :=
fun P h0 hs n => Nat.recAux h0 (fun n a => hs n a) n
-/
#guard_msgs in
#print m9c_nat_ind

/--
info: theorem M9cLean.m9c_bool : ∀ (P : Bool → Prop), P false → P true → ∀ (b : Bool), P b :=
fun P h0 h1 b => Bool.casesOn b h0 h1
-/
#guard_msgs in
#print m9c_bool

/-! ### Minimality: no proof at N − 1 -/

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example : ∀ n : Nat, n = 0 ∨ ∃ k, n = k + 1 := by set_option solve_by_sat.induction true in solve_by_sat [Eq.refl] (nodes := 5)

/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 3)

/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Nat → Prop) (h0 : ∀ m, P 0 m) (hs : ∀ k m, P k (m + 1) → P (k + 1) m) : ∀ n m, P n m := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 3)

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example : ∀ n : Nat, 0 + n = n := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in solve_by_sat [Nat.add_zero, Nat.add_assoc] (nodes := 6)

/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
example (P : List Nat → Prop) (h0 : P []) (hs : ∀ a l, P l → P (a :: l)) : ∀ l, P l := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 3)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (P : Tree → Prop) (hl : P .leaf) (hn : ∀ l r, P l → P r → P (.node l r)) : ∀ t, P t := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 4)

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Nat → Prop) (h00 : P 0 0) (h0s : ∀ m, P 0 m → P 0 (m + 1))
    (hs : ∀ n m, P n m → P (n + 1) m) : ∀ n m, P n m := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 6)

/-- error: solve_by_sat: no proof with at most 2 nodes exists in the class -/
#guard_msgs in
example (P : Bool → Prop) (h0 : P false) (h1 : P true) : ∀ b, P b := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 2)

/-! ### With `induction` off: no proof at the same N -/

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example : ∀ n : Nat, n = 0 ∨ ∃ k, n = k + 1 := by set_option solve_by_sat.induction false in solve_by_sat [Eq.refl] (nodes := 6)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n := by
  set_option solve_by_sat.induction false in solve_by_sat [] (nodes := 4)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Nat → Prop) (h0 : ∀ m, P 0 m) (hs : ∀ k m, P k (m + 1) → P (k + 1) m) : ∀ n m, P n m := by
  set_option solve_by_sat.induction false in solve_by_sat [] (nodes := 4)

/-- error: solve_by_sat: no proof with at most 7 nodes exists in the class -/
#guard_msgs in
example : ∀ n : Nat, 0 + n = n := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction false in solve_by_sat [Nat.add_zero, Nat.add_assoc] (nodes := 7)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (P : List Nat → Prop) (h0 : P []) (hs : ∀ a l, P l → P (a :: l)) : ∀ l, P l := by
  set_option solve_by_sat.induction false in solve_by_sat [] (nodes := 4)

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (P : Tree → Prop) (hl : P .leaf) (hn : ∀ l r, P l → P r → P (.node l r)) : ∀ t, P t := by
  set_option solve_by_sat.induction false in solve_by_sat [] (nodes := 5)

/-- error: solve_by_sat: no proof with at most 7 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Nat → Prop) (h00 : P 0 0) (h0s : ∀ m, P 0 m → P 0 (m + 1))
    (hs : ∀ n m, P n m → P (n + 1) m) : ∀ n m, P n m := by
  set_option solve_by_sat.induction false in solve_by_sat [] (nodes := 7)

/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
example (P : Bool → Prop) (h0 : P false) (h1 : P true) : ∀ b, P b := by
  set_option solve_by_sat.induction false in solve_by_sat [] (nodes := 3)

/-! ### The default eliminator against the raw `Nat.rec` (M9_DESIGN 5.4)

With `solve_by_sat.inductionRaw` (testing only), the rule uses `Nat.rec`, whose cases are `Nat.zero` and
`Nat.succ n`: `h0 : P 0` and `hs` (at `k + 1`) do not match them, so there is no proof. -/

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
set_option solve_by_sat.inductionRaw true in
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 6)

/-! ### Escape: a field of a case child cannot reach a goal outside its subtree

`hc`'s premise `∀ n, n = 0 ∨ n = x` would follow by cases on `n` only with `x` the case's field `k + 1`; but `x` is
chosen where `hc` is applied, outside the case child. -/

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (R : Prop) (hc : ∀ x : Nat, (∀ n : Nat, n = 0 ∨ n = x) → R) : R := by
  set_option solve_by_sat.induction true in solve_by_sat [Eq.refl] (nodes := 6)

/-! ### 6.9: a type the candidate test leaves out gets no rule, and `verbose` says why -/

/--
info: solve_by_sat: induction: no rule on x: the field isLt of Fin.mk is a proof
---
info: solve_by_sat: induction: 0 rules; no rule: x: the field isLt of Fin.mk is a proof
---
error: solve_by_sat: no proof with at most 3 nodes exists in the class
-/
#guard_msgs in
set_option solve_by_sat.verbose true in
example (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ x, P x := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 3)

end induction9c

end M9cLean
