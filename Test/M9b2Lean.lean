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
  set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 4)

theorem m9b2_contrapos (A B : Prop) : (¬B → ¬A) → A → B := by
  set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 5)

-- `a ≤ b` from `¬ b < a`: assume `¬ a ≤ b`, then `b < a` by `Nat.lt_of_not_le`
theorem m9b2_order (a b : Nat) (h : ¬ b < a) : a ≤ b := by
  set_option solve_by_sat.byContra true in solve_by_sat [Nat.lt_of_not_le] (nodes := 5)

/-! ### By cases -/

theorem m9b2_split (A B : Prop) : (A → B) → (¬A → B) → B := by
  set_option solve_by_sat.byCases true in solve_by_sat [] (nodes := 6)

-- a split on `x ≤ y`; its second case gives `y < x` by `Nat.lt_of_not_le`
theorem m9b2_split_le (x y : Nat) (P : Prop) (h1 : x ≤ y → P) (h2 : y < x → P) : P := by
  set_option solve_by_sat.byCases true in solve_by_sat [Nat.lt_of_not_le] (nodes := 7)

-- a split on the equation `a = b`
theorem m9b2_split_eq (a b : Nat) (P : Prop) (h1 : a = b → P) (h2 : a ≠ b → P) : P := by
  set_option solve_by_sat.byCases true in solve_by_sat [] (nodes := 6)

-- a split on `a = b` with rewriting: in the first case, `P a` is rewritten to `P b` by the case hypothesis
theorem m9b2_split_rewrite (a b : Nat) (P : Nat → Prop) (ha : P a) (h : a ≠ b → P b) : P b := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.byCases true in solve_by_sat [] (nodes := 8)

-- fix A: the split is on `Q x`, where `x` is the variable of the case hypothesis `Q x → C` of `∃ x, Q x → C`; its
-- excluded-middle clause is local to that case position
theorem m9b2_split_case (C : Prop) (Q : Nat → Prop) (h : ∃ x, (Q x → C)) (h2 : ∀ x, ¬ Q x → C) : C := by
  set_option solve_by_sat.cases true in set_option solve_by_sat.byCases true in solve_by_sat [] (nodes := 7)

/-! ### A candidate with a level variable (found by `run_all` after step 6)

A case position copies a constant's universe variables like its term variables, so a candidate from a case
hypothesis can have a level variable (here `?u`, the universe of `lvlEx`'s `α`). Before the fix, its
excluded-middle clause was compiled without the level variables in force: the universe came back as the fixed
level `u`, the case hypothesis's head check refused it, and the compiler raised an internal error (M9Lean's
`liberalFix9a5` goal, below). The decoder gives such a universe a fresh level metavariable, fixed by the values'
types. -/

section levels
universe u

def Goal9b2 : Prop := True
theorem lvlEx {α : Type u} (a : α) : ∃ x : α, (x = a → Goal9b2) := ⟨a, fun _ => trivial⟩

-- the split on `x = a`, local to the case position of `lvlEx a`, with `x : Nat` and the level `?u := 0`. Not at its
-- least N: at 7 the split is on the root target `Goal9b2` (a split on the root target is always possible where the
-- split inside the case is, at no more nodes), so the test is at 8, where the solver's proof uses the case's split;
-- `#print` pins it
theorem m9b2_split_level (a : Nat) (h2 : ∀ x : Nat, x ≠ a → Goal9b2) : Goal9b2 := by
  set_option solve_by_sat.cases true in set_option solve_by_sat.byCases true in solve_by_sat [lvlEx] (nodes := 8)

/--
info: theorem M9b2Lean.m9b2_split_level : ∀ (a : Nat), (∀ (x : Nat), x ≠ a → Goal9b2) → Goal9b2 :=
fun a h2 =>
  Exists.elim (lvlEx a) fun x x_1 =>
    Exists.elim (lvlEx a) fun x x_2 => Or.elim (Classical.em (x = a)) (fun x => x_2 x) fun x_3 => h2 x fun a => x_3 a
-/
#guard_msgs in
#print m9b2_split_level

-- without `byCases`, no proof at 9
/-- error: solve_by_sat: no proof with at most 9 nodes exists in the class -/
#guard_msgs in
example (a : Nat) (h2 : ∀ x : Nat, x ≠ a → Goal9b2) : Goal9b2 := by
  set_option solve_by_sat.cases true in solve_by_sat [lvlEx] (nodes := 9)

end levels

-- M9Lean's `liberalFix9a5` goal with `byCases`: its candidates include `∃ h : i < l.length, l[i] = a` (from the case
-- hypothesis of `List.getElem_of_mem`'s `∃`, with the universe of `α` a level variable); no internal error, and the
-- same answer as without the option
/-- error: solve_by_sat: no proof with at most 1 nodes exists in the class -/
#guard_msgs in
set_option maxHeartbeats 0 in
example {α} {a : α} {l : List α} (h : a ∈ l) : ∃ n : Nat, l[n]? = some a := by
  set_option solve_by_sat.iffEq true in set_option solve_by_sat.rewrite true in set_option solve_by_sat.rewriteLiberal true in set_option solve_by_sat.cases true in set_option solve_by_sat.byCases true in solve_by_sat [List.getElem?_eq_getElem, List.getElem_of_mem] (nodes := 1)

/-! ### An induction inside a contradiction (6.13) -/

-- the step `P (k + 1)` (a re-entry with `n := k + 1`) by contradiction: `hs k` refutes `P k`, the induction
-- hypothesis; the premise `¬ P (k + 1)` of `hs` is proved by `¬tgt`, whose resumed premise `P (k + 1)` is the
-- hypothesis of that premise
theorem m9b2_ind_contra (P : Nat → Prop) (h0 : P 0) (hs : ∀ n, ¬ P (n + 1) → ¬ P n) : ∀ n, P n := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 7)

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
  set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 3)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (A B : Prop) : (¬B → ¬A) → A → B := by
  set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 4)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (h : ¬ b < a) : a ≤ b := by
  set_option solve_by_sat.byContra true in solve_by_sat [Nat.lt_of_not_le] (nodes := 4)

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (A B : Prop) : (A → B) → (¬A → B) → B := by
  set_option solve_by_sat.byCases true in solve_by_sat [] (nodes := 5)

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (x y : Nat) (P : Prop) (h1 : x ≤ y → P) (h2 : y < x → P) : P := by
  set_option solve_by_sat.byCases true in solve_by_sat [Nat.lt_of_not_le] (nodes := 6)

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (P : Prop) (h1 : a = b → P) (h2 : a ≠ b → P) : P := by
  set_option solve_by_sat.byCases true in solve_by_sat [] (nodes := 5)

/-- error: solve_by_sat: no proof with at most 7 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (P : Nat → Prop) (ha : P a) (h : a ≠ b → P b) : P b := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.byCases true in solve_by_sat [] (nodes := 7)

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (C : Prop) (Q : Nat → Prop) (h : ∃ x, (Q x → C)) (h2 : ∀ x, ¬ Q x → C) : C := by
  set_option solve_by_sat.cases true in set_option solve_by_sat.byCases true in solve_by_sat [] (nodes := 6)

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ n, ¬ P (n + 1) → ¬ P n) : ∀ n, P n := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 6)

/-! ### Without the option each needs: no proof at the same N -/

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (A : Prop) : ¬¬A → A := by
  set_option solve_by_sat.byContra false in solve_by_sat [] (nodes := 4)

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (A B : Prop) : (¬B → ¬A) → A → B := by
  set_option solve_by_sat.byContra false in solve_by_sat [] (nodes := 5)

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (h : ¬ b < a) : a ≤ b := by
  set_option solve_by_sat.byContra false in solve_by_sat [Nat.lt_of_not_le] (nodes := 5)

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (A B : Prop) : (A → B) → (¬A → B) → B := by
  set_option solve_by_sat.byCases false in solve_by_sat [] (nodes := 6)

/-- error: solve_by_sat: no proof with at most 7 nodes exists in the class -/
#guard_msgs in
example (x y : Nat) (P : Prop) (h1 : x ≤ y → P) (h2 : y < x → P) : P := by
  set_option solve_by_sat.byCases false in solve_by_sat [Nat.lt_of_not_le] (nodes := 7)

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (P : Prop) (h1 : a = b → P) (h2 : a ≠ b → P) : P := by
  set_option solve_by_sat.byCases false in solve_by_sat [] (nodes := 6)

/-- error: solve_by_sat: no proof with at most 8 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (P : Nat → Prop) (ha : P a) (h : a ≠ b → P b) : P b := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.byCases false in solve_by_sat [] (nodes := 8)

-- fix A: with `cases` but without `byCases`
/-- error: solve_by_sat: no proof with at most 7 nodes exists in the class -/
#guard_msgs in
example (C : Prop) (Q : Nat → Prop) (h : ∃ x, (Q x → C)) (h2 : ∀ x, ¬ Q x → C) : C := by
  set_option solve_by_sat.cases true in set_option solve_by_sat.byCases false in solve_by_sat [] (nodes := 7)

/-- error: solve_by_sat: no proof with at most 7 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ n, ¬ P (n + 1) → ¬ P n) : ∀ n, P n := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.byContra false in solve_by_sat [] (nodes := 7)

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
  set_option solve_by_sat.byCases true in solve_by_sat [] (nodes := 6)

-- `link`: `P a` from `P c`: without the link, the resumed premise may be `P c`
/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (P : Nat → Prop) (a c : Nat) (hc : P c) : P a := by
  set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 6)

/--
error: solve_by_sat: decoder failed on a satisfiable CNF (bug).
skeleton: fun P#0 a#1 c#2 hc => byContra@0(fun ¬tgt@0 => ¬tgt@0(fun P#0 a#1 c#2 hc => hc))
error: node 2: the head P✝ c✝ of hc does not unify with the target P✝ a✝
-/
#guard_msgs in
set_option solve_by_sat.byContraMutant "link" in
example (P : Nat → Prop) (a c : Nat) (hc : P c) : P a := by
  set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 3)

-- `scope`: `¬tgt` applied outside its position
/--
error: solve_by_sat: decoder failed on a satisfiable CNF (bug).
skeleton: fun A#0 a1@g0 => byContra@0(fun ¬tgt@0 => a1@g0(fun a0@g1 => ¬tgt@0(fun A#0 a1@g0 => a0@g1)))
error: the introducing node 0 of node 2 has no parent
-/
#guard_msgs in
set_option solve_by_sat.byContraMutant "scope" in
example (A : Prop) : ¬¬A → A := by
  set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 4)

end tests9b2

end M9b2Lean
