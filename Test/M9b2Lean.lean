/-
Milestone 9b-2 (M9_PLAN 6.12, amendment 6.13): case splits on a proposition (`byCases`) and proof by contradiction
(`byContra`), through the tactic.

Each test of 6.12 and 6.13 is proved at its least N (with the bounds model check, and checked by the kernel), fails
with the no-proof message at N − 1, and fails at N with the option it needs off (set explicitly to `false`, so that
the file also passes with the options set on the command line):
- by contradiction: `¬¬A → A`; `(¬B → ¬A) → A → B`; an order fact on `Nat` from a listed lemma;
- by cases: `(A → B) → (¬A → B) → B`; a split on `x ≤ y` with a listed `Nat` lemma; a split on an equation `a = b`;
  one combined with `rewrite`;
- fix A (6.13): a split on a proposition about the variable of a case hypothesis (`Q x` after `∃ x, Q x → C`), with
  `cases` and `byCases`, which fails without `byCases`;
- an induction inside a contradiction (6.13): the step of an induction proved by contradiction, whose `¬tgt` resumes
  the re-entered goal (9c's sb carried along the resume edge).
The axioms (`Lean.collectAxioms`): a proof found with both options off has no `Classical.choice`, one found with
`byContra` or `byCases` has it. The mutation checks of 6.12 at the level of the tactic (testing option
`solve_by_sat.byContraMutant`): `em` (the decoder's excluded middle on `¬p`), `link` (the resume premise not linked)
and `scope` (`¬tgt` usable outside its position) each give a decoder rejection; the differential test
`test_m9b2diff` checks `link`, `scope` and `sb` on random and hand forests.

Run: `lake env lean Test/M9b2Lean.lean` — success means no errors.
-/
import SolveBySat

#guard !(SolveBySat.CompileOptions.byCases {})
#guard !(SolveBySat.CompileOptions.byContra {})
#guard !SolveBySat.solve_by_sat.byCases.defValue
#guard !SolveBySat.solve_by_sat.byContra.defValue
#guard SolveBySat.solve_by_sat.byContraMutant.defValue == ""

namespace M9b2Lean

section tests9b2
set_option solve_by_sat.checkBounds true
set_option maxHeartbeats 0

/-! ### By contradiction -/

theorem m9b2_dne (A : Prop) : ¬¬A → A := by
  solve_by_sat [] (nodes := 4) (byContra := true)

theorem m9b2_contrapos (A B : Prop) : (¬B → ¬A) → A → B := by
  solve_by_sat [] (nodes := 5) (byContra := true)

-- `a ≤ b` from `¬ b < a`: assume `¬ a ≤ b`, then `b < a` by `Nat.lt_of_not_le`
theorem m9b2_order (a b : Nat) (h : ¬ b < a) : a ≤ b := by
  solve_by_sat [Nat.lt_of_not_le] (nodes := 5) (byContra := true)

/-! ### By cases -/

theorem m9b2_split (A B : Prop) : (A → B) → (¬A → B) → B := by
  solve_by_sat [] (nodes := 6) (byCases := true)

-- a split on `x ≤ y`; its second case gives `y < x` by `Nat.lt_of_not_le`
theorem m9b2_split_le (x y : Nat) (P : Prop) (h1 : x ≤ y → P) (h2 : y < x → P) : P := by
  solve_by_sat [Nat.lt_of_not_le] (nodes := 7) (byCases := true)

-- a split on the equation `a = b`
theorem m9b2_split_eq (a b : Nat) (P : Prop) (h1 : a = b → P) (h2 : a ≠ b → P) : P := by
  solve_by_sat [] (nodes := 6) (byCases := true)

-- a split on `a = b` with rewriting: in the first case, `P a` is rewritten to `P b` by the case hypothesis
theorem m9b2_split_rewrite (a b : Nat) (P : Nat → Prop) (ha : P a) (h : a ≠ b → P b) : P b := by
  solve_by_sat [] (nodes := 8) (rewrite := true) (byCases := true)

-- fix A: the split is on `Q x`, where `x` is the variable of the case hypothesis `Q x → C` of `∃ x, Q x → C`; its
-- excluded-middle clause is local to that case position
theorem m9b2_split_case (C : Prop) (Q : Nat → Prop) (h : ∃ x, (Q x → C)) (h2 : ∀ x, ¬ Q x → C) : C := by
  solve_by_sat [] (nodes := 7) (cases := true) (byCases := true)

/-! ### An induction inside a contradiction (6.13) -/

-- the step `P (k + 1)` (a re-entry with `n := k + 1`) by contradiction: `hs k` refutes `P k`, the induction
-- hypothesis; the premise `¬ P (k + 1)` of `hs` is proved by `¬tgt`, whose resumed premise `P (k + 1)` is the
-- hypothesis of that premise
theorem m9b2_ind_contra (P : Nat → Prop) (h0 : P 0) (hs : ∀ n, ¬ P (n + 1) → ¬ P n) : ∀ n, P n := by
  solve_by_sat [] (nodes := 7) (induction := true) (byContra := true)

-- the terms
/--
info: theorem M9b2Lean.m9b2_dne : ∀ (A : Prop), ¬¬A → A :=
fun A a => Classical.byContradiction fun x => a fun a => x a
-/
#guard_msgs in
#print m9b2_dne

/--
info: theorem M9b2Lean.m9b2_split : ∀ (A B : Prop), (A → B) → (¬A → B) → B :=
fun A B a a_1 => Or.elim (Classical.em B) (fun x => x) fun x => a_1 fun a_2 => x (a a_2)
-/
#guard_msgs in
#print m9b2_split

/-! ### Minimality: no proof at N − 1 -/

/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
example (A : Prop) : ¬¬A → A := by
  solve_by_sat [] (nodes := 3) (byContra := true)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (A B : Prop) : (¬B → ¬A) → A → B := by
  solve_by_sat [] (nodes := 4) (byContra := true)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (h : ¬ b < a) : a ≤ b := by
  solve_by_sat [Nat.lt_of_not_le] (nodes := 4) (byContra := true)

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (A B : Prop) : (A → B) → (¬A → B) → B := by
  solve_by_sat [] (nodes := 5) (byCases := true)

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (x y : Nat) (P : Prop) (h1 : x ≤ y → P) (h2 : y < x → P) : P := by
  solve_by_sat [Nat.lt_of_not_le] (nodes := 6) (byCases := true)

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (P : Prop) (h1 : a = b → P) (h2 : a ≠ b → P) : P := by
  solve_by_sat [] (nodes := 5) (byCases := true)

/-- error: solve_by_sat: no proof with at most 7 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (P : Nat → Prop) (ha : P a) (h : a ≠ b → P b) : P b := by
  solve_by_sat [] (nodes := 7) (rewrite := true) (byCases := true)

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (C : Prop) (Q : Nat → Prop) (h : ∃ x, (Q x → C)) (h2 : ∀ x, ¬ Q x → C) : C := by
  solve_by_sat [] (nodes := 6) (cases := true) (byCases := true)

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ n, ¬ P (n + 1) → ¬ P n) : ∀ n, P n := by
  solve_by_sat [] (nodes := 6) (induction := true) (byContra := true)

/-! ### Without the option each needs: no proof at the same N -/

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (A : Prop) : ¬¬A → A := by
  solve_by_sat [] (nodes := 4) (byContra := false)

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (A B : Prop) : (¬B → ¬A) → A → B := by
  solve_by_sat [] (nodes := 5) (byContra := false)

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (h : ¬ b < a) : a ≤ b := by
  solve_by_sat [Nat.lt_of_not_le] (nodes := 5) (byContra := false)

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (A B : Prop) : (A → B) → (¬A → B) → B := by
  solve_by_sat [] (nodes := 6) (byCases := false)

/-- error: solve_by_sat: no proof with at most 7 nodes exists in the class -/
#guard_msgs in
example (x y : Nat) (P : Prop) (h1 : x ≤ y → P) (h2 : y < x → P) : P := by
  solve_by_sat [Nat.lt_of_not_le] (nodes := 7) (byCases := false)

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (P : Prop) (h1 : a = b → P) (h2 : a ≠ b → P) : P := by
  solve_by_sat [] (nodes := 6) (byCases := false)

/-- error: solve_by_sat: no proof with at most 8 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (P : Nat → Prop) (ha : P a) (h : a ≠ b → P b) : P b := by
  solve_by_sat [] (nodes := 8) (rewrite := true) (byCases := false)

-- fix A: with `cases` but without `byCases`
/-- error: solve_by_sat: no proof with at most 7 nodes exists in the class -/
#guard_msgs in
example (C : Prop) (Q : Nat → Prop) (h : ∃ x, (Q x → C)) (h2 : ∀ x, ¬ Q x → C) : C := by
  solve_by_sat [] (nodes := 7) (cases := true) (byCases := false)

/-- error: solve_by_sat: no proof with at most 7 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ n, ¬ P (n + 1) → ¬ P n) : ∀ n, P n := by
  solve_by_sat [] (nodes := 7) (induction := true) (byContra := false)

/-! ### Axioms (`Lean.collectAxioms`): classical only with the options -/

theorem m9b2_off (A B : Prop) : (A → B) → A → B := by
  solve_by_sat [] (nodes := 3)

open Lean in
run_cmd Elab.Command.liftCoreM do
  let off ← collectAxioms ``m9b2_off
  if off.contains ``Classical.choice then throwError "m9b2_off depends on Classical.choice: {off}"
  for n in #[``m9b2_dne, ``m9b2_contrapos, ``m9b2_order, ``m9b2_split, ``m9b2_split_le, ``m9b2_split_eq,
             ``m9b2_split_rewrite, ``m9b2_split_case, ``m9b2_ind_contra] do
    let ax ← collectAxioms n
    unless ax.contains ``Classical.choice do throwError "{n} does not depend on Classical.choice: {ax}"

/-- info: 'M9b2Lean.m9b2_off' does not depend on any axioms -/
#guard_msgs in
#print axioms m9b2_off

/-- info: 'M9b2Lean.m9b2_dne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms m9b2_dne

/-! ### Mutation checks (6.12) at the level of the tactic: a decoder rejection -/

-- `em`: the excluded middle on `¬B` in place of `B`
/--
error: solve_by_sat: decoder failed on a satisfiable CNF (bug).
skeleton: fun A#0 B#1 a2@g0 a3@g0 => em0.Or.elim(fun em0.Or.elim.case1 => em0.Or.elim.case1, fun em0.Or.elim.case2 => a3@g0(fun a0@g2 => em0.Or.elim.case2(a2@g0(a0@g2))))
error: node 1: the head B✝ → False of em0.Or.elim.case1 does not unify with the target B✝
-/
#guard_msgs in
set_option solve_by_sat.byContraMutant "em" in
example (A B : Prop) : (A → B) → (¬A → B) → B := by
  solve_by_sat [] (nodes := 6) (byCases := true)

-- `link`: `P a` from `P c`: without the link, the resumed premise may be `P c`
/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Prop) (a c : Nat) (hc : P c) : P a := by
  solve_by_sat [] (nodes := 6) (byContra := true)

/--
error: solve_by_sat: decoder failed on a satisfiable CNF (bug).
skeleton: fun P#0 a#1 c#2 hc => byContra@0(fun ¬tgt@0 => ¬tgt@0(fun P#0 a#1 c#2 hc => hc))
error: node 2: the head P✝ c✝ of hc does not unify with the target P✝ a✝
-/
#guard_msgs in
set_option solve_by_sat.byContraMutant "link" in
example (P : Nat → Prop) (a c : Nat) (hc : P c) : P a := by
  solve_by_sat [] (nodes := 3) (byContra := true)

-- `scope`: `¬tgt` applied outside its position
/--
error: solve_by_sat: decoder failed on a satisfiable CNF (bug).
skeleton: fun A#0 a1@g0 => byContra@0(fun ¬tgt@0 => a1@g0(fun a0@g1 => ¬tgt@0(fun A#0 a1@g0 => a0@g1)))
error: the introducing node 0 of node 2 has no parent
-/
#guard_msgs in
set_option solve_by_sat.byContraMutant "scope" in
example (A : Prop) : ¬¬A → A := by
  solve_by_sat [] (nodes := 4) (byContra := true)

end tests9b2

end M9b2Lean
