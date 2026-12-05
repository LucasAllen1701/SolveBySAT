/-
Milestone 9, stage 9b-2 (M9_PLAN 6.12): a benchmark of classical proofs.

24 goals in three areas, 8 each, in Lean core only. Each goal is a theorem whose statement is the goal (the harness
reads it as a Tier A goal: the theorem's type), with an ordinary Lean proof by `intro`, `exact`, `cases`, `induction`,
`rw`, `by_cases` and `Classical.byContradiction`, and no `simp`, `omega` or `decide`. Core Lean 4.36.0 has no
`by_contra` tactic (it is Batteries' and Mathlib's), so a proof by contradiction is written
`apply Classical.byContradiction; intro hn`, or `Classical.byContradiction (fun hn => …)` inside a term. Each proof
follows the proof the class of 6.12 would find, so that its hand count can be read off it.

Above each theorem:
- `H`: the lemmas that proof uses (the constants `solve_by_sat` is given). The rewriting steps (`rw`) are the
  generated rules of `rewrite` (substitution, congruence and the equality core), which are not listed;
- `label`: what the proof needs: `byContra` (proof by contradiction) or `byCases` (a case split on a proposition),
  and also `cases` (it eliminates an `∨` or an `∃`), `rewrite` (it rewrites with an equation) or `induction`;
- `count`: the hand count, the number of nodes its proof needs in the class of 6.12, with its breakdown, counted as
  in 9c's benchmark: every node counts 1 for the clause it applies. A contradiction rule counts 1 and its case child 1
  for the clause it applies (a clause with head `False`); a case split counts 1 (the elimination clause of
  `p ∨ ¬p`, which has no premise) and each case child 1 for its clause; an elimination clause of 9b counts 1 with its
  source clause (it has the source's premises); a hypothesis `¬tgt` (the contradiction rule's), a case hypothesis
  (`p`, `¬p`, or 9b's), a local hypothesis, an induction hypothesis, a lemma, a built-in introduction rule
  (`Or.inl`, `Or.inr`, `Exists.intro`) and a generated rule each count 1. It was worked out before any 9b-2 code; it is
  a prediction, used to diagnose failures, not a stop rule;
- `split` (case splits only): the proposition split on, and whether it is a `byCases` candidate under 6.12's rule (an
  atom template of the forest after preprocessing, with no clause variable, not `True` or `False`), with the
  reason.

The manifest `eval/m9b2/bench4.jsonl` has one record per goal: key, thm, area, statement, H, label, count, its
breakdown, and for a case split the proposition and its candidate status. This file and the manifest were committed
before any 9b-2 code and are not changed after that commit. No outcome is pre-registered; N is at most 10.
-/

namespace MathBench4

/-! ## Area 1: proof by contradiction, in logic and orders -/

-- H: []  label: byContra
-- count: 4 = byContra 1 + case (h, ¬tgt, local A) 3
theorem contra_dne (A : Prop) (h : ¬¬A) : A := by
  apply Classical.byContradiction
  intro hn
  exact h (fun a => hn a)

-- H: []  label: byContra
-- count: 5 = byContra 1 + case (h, ¬tgt, local B, ha) 4
theorem contra_contrapos (A B : Prop) (h : ¬B → ¬A) (ha : A) : B := by
  apply Classical.byContradiction
  intro hn
  exact h (fun b => hn b) ha

-- H: []  label: byContra
-- count: 6 = byContra 1 + case (¬tgt, h, byContra on B, ¬tgt of the root, local A) 5
theorem contra_peirce (A B : Prop) (h : (A → B) → A) : A := by
  apply Classical.byContradiction
  intro hn
  exact hn (h (fun a => Classical.byContradiction (fun _ => hn a)))

-- H: []  label: byContra
-- count: 7 = byContra 1 + case (h, byContra on P x, ¬tgt of the root, Exists.intro, ¬tgt of P x, local P x) 6
theorem contra_not_forall (α : Type) (P : α → Prop) (h : ¬∀ x, P x) : ∃ x, ¬P x := by
  apply Classical.byContradiction
  intro hn
  exact h (fun x => Classical.byContradiction (fun hp => hn ⟨x, fun px => hp px⟩))

-- H: []  label: byContra
-- count: 5 = byContra 1 + case (h, Exists.intro, ¬tgt, local P x) 4
theorem contra_forall_of_not_exists (α : Type) (P : α → Prop) (h : ¬∃ x, ¬P x) : ∀ x, P x := by
  intro x
  apply Classical.byContradiction
  intro hn
  exact h ⟨x, fun px => hn px⟩

-- H: [Nat.lt_of_not_le]  label: byContra
-- count: 5 = byContra 1 + case (h, Nat.lt_of_not_le, ¬tgt, local a ≤ b) 4
theorem contra_le_of_not_lt (a b : Nat) (h : ¬b < a) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  exact h (Nat.lt_of_not_le (fun hab => hn hab))

-- H: [Nat.le_trans, Nat.lt_of_not_le]  label: byContra
-- count: 7 = Nat.le_trans 1 + hab 1 + byContra on b ≤ c 1 + case (h, Nat.lt_of_not_le, ¬tgt, local b ≤ c) 4
theorem contra_le_trans (a b c : Nat) (hab : a ≤ b) (h : ¬c < b) : a ≤ c := by
  exact Nat.le_trans hab (Classical.byContradiction (fun hn => h (Nat.lt_of_not_le (fun hbc => hn hbc))))

-- H: [Nat.lt_irrefl]  label: byContra
-- count: 5 = byContra 1 + case (Nat.lt_irrefl, h, ¬tgt, local P) 4
theorem contra_irrefl (a : Nat) (P : Prop) (h : ¬P → a < a) : P := by
  apply Classical.byContradiction
  intro hn
  exact Nat.lt_irrefl a (h (fun p => hn p))

/-! ## Area 2: case splits on a proposition, in logic, orders and equalities -/

-- H: []  label: byCases
-- count: 6 = byCases 1 + pos (h1, A) 2 + neg (h2, ¬A, local A) 3
-- split: A  candidate: yes (the premise of h1)
theorem split_basic (A B : Prop) (h1 : A → B) (h2 : ¬A → B) : B := by
  by_cases ha : A
  · exact h1 ha
  · exact h2 (fun a => ha a)

-- H: []  label: byCases
-- count: 7 = byCases 1 + pos (Or.inr, h, A) 3 + neg (Or.inl, ¬A, local A) 3
-- split: A  candidate: yes (the premise of h)
theorem split_imp_not_or (A B : Prop) (h : A → B) : ¬A ∨ B := by
  by_cases ha : A
  · exact Or.inr (h ha)
  · exact Or.inl (fun a => ha a)

-- H: []  label: byCases
-- count: 6 = byCases 1 + pos (Or.inl, A) 2 + neg (Or.inr, ¬A, local A) 3
-- split: A  candidate: yes (the target of Or.inl's goal position)
theorem split_em (A : Prop) : A ∨ ¬A := by
  by_cases ha : A
  · exact Or.inl ha
  · exact Or.inr (fun a => ha a)

-- H: [Nat.lt_of_not_le]  label: byCases
-- count: 9 = byCases 1 + pos (Exists.intro, h1, x ≤ y) 3 + neg (Exists.intro, h2, Nat.lt_of_not_le, ¬(x ≤ y),
-- local x ≤ y) 5
-- split: x ≤ y  candidate: yes (the premise of h1)
theorem split_le_exists (x y : Nat) (P : Nat → Prop) (h1 : x ≤ y → P y) (h2 : y < x → P x) : ∃ z, P z := by
  by_cases hxy : x ≤ y
  · exact ⟨y, h1 hxy⟩
  · exact ⟨x, h2 (Nat.lt_of_not_le (fun h => hxy h))⟩

-- H: [Nat.lt_of_not_le]  label: byCases
-- count: 7 = byCases 1 + pos (Or.inl, x ≤ y) 2 + neg (Or.inr, Nat.lt_of_not_le, ¬(x ≤ y), local x ≤ y) 4
-- split: x ≤ y  candidate: yes (the target of Or.inl's goal position)
theorem split_le_or_lt (x y : Nat) : x ≤ y ∨ y < x := by
  by_cases hxy : x ≤ y
  · exact Or.inl hxy
  · exact Or.inr (Nat.lt_of_not_le (fun h => hxy h))

-- H: [Nat.lt_or_lt_of_ne]  label: byCases
-- count: 7 = byCases 1 + pos (Or.inl, a = b) 2 + neg (Or.inr, Nat.lt_or_lt_of_ne, ¬(a = b), local a = b) 4
-- split: a = b  candidate: yes (the target of Or.inl's goal position)
theorem split_eq_trichotomy (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  by_cases hab : a = b
  · exact Or.inl hab
  · exact Or.inr (Nat.lt_or_lt_of_ne (fun h => hab h))

-- H: []  label: byCases
-- count: 6 = byCases 1 + pos (h1, a = b) 2 + neg (h2, ¬(a = b), local a = b) 3
-- split: a = b  candidate: yes (the premise of h1)
theorem split_eq_cases (a b : Nat) (P : Prop) (h1 : a = b → P) (h2 : a ≠ b → P) : P := by
  by_cases hab : a = b
  · exact h1 hab
  · exact h2 (fun h => hab h)

-- H: []  label: byCases
-- count: 6 = byCases 1 + pos (h1, P n) 2 + neg (h2, ¬P n, local P n) 3
-- split: P n  candidate: no (P n occurs only as P ?n, with h1's and h2's clause variable)
theorem split_not_candidate (P : Nat → Prop) (h1 : ∀ n, P n → P (n + 1)) (h2 : ∀ n, ¬P n → P (n + 1)) (n : Nat) :
    P (n + 1) := by
  by_cases hp : P n
  · exact h1 n hp
  · exact h2 n (fun p => hp p)

/-! ## Area 3: classical proofs combined with `cases`, `rewrite` or `induction` -/

-- H: []  label: byContra+cases
-- count: 8 = byContra 1 + case (Or.elim of h, ¬tgt, local A, inl (hb, B) 2, inr (hc, C) 2) 7
theorem mixed_contra_or (A B C : Prop) (h : ¬A → B ∨ C) (hb : ¬B) (hc : ¬C) : A := by
  apply Classical.byContradiction
  intro hn
  cases h (fun a => hn a) with
  | inl b => exact hb b
  | inr c => exact hc c

-- H: []  label: byCases+cases
-- count: 9 = byCases 1 + pos (Or.elim of h1, A, inl (hb, B) 2, inr (C) 1) 5 + neg (h2, ¬A, local A) 3
-- split: A  candidate: yes (the premise of h1)
theorem mixed_split_or (A B C : Prop) (h1 : A → B ∨ C) (h2 : ¬A → C) (hb : B → C) : C := by
  by_cases ha : A
  · cases h1 ha with
    | inl b => exact hb b
    | inr c => exact c
  · exact h2 (fun a => ha a)

-- H: []  label: byContra+rewrite
-- count: 7 = byContra 1 + case (¬tgt, substitution, h, ¬tgt, local P b, hp) 6
theorem mixed_contra_rewrite (a b : Nat) (P : Nat → Prop) (hp : P a) (h : ¬P b → b = a) : P b := by
  apply Classical.byContradiction
  intro hn
  apply hn
  rw [h (fun pb => hn pb)]
  exact hp

-- H: []  label: byCases+rewrite
-- count: 7 = byCases 1 + pos (substitution, b = a, h1) 3 + neg (h2, ¬(b = a), local b = a) 3
-- split: b = a  candidate: yes (the premise of h2, after `≠` is unfolded)
theorem mixed_split_rewrite (a b : Nat) (f : Nat → Nat) (h1 : f a = 0) (h2 : b ≠ a → f b = 0) : f b = 0 := by
  by_cases hba : b = a
  · rw [hba]
    exact h1
  · exact h2 (fun h => hba h)

-- H: []  label: byContra+induction
-- count: 7 = induction 1 + zero (h0) 1 + succ (byContra, hs, ¬tgt, local P (k + 1), IH) 5
theorem mixed_contra_induction (P : Nat → Prop) (h0 : P 0) (hs : ∀ n, ¬P (n + 1) → ¬P n) : ∀ n, P n := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih =>
    apply Classical.byContradiction
    intro hn
    exact hs k (fun p => hn p) ih

-- H: []  label: byCases+induction
-- count: 9 = induction 1 + zero (h0) 1 + succ (byCases, pos (h1, Q, IH), neg (h2, ¬Q, local Q)) 7
-- split: Q  candidate: yes (the premise of h1)
theorem mixed_split_induction (P : Nat → Prop) (Q : Prop) (h0 : P 0) (h1 : Q → ∀ n, P n → P (n + 1))
    (h2 : ¬Q → ∀ n, P (n + 1)) : ∀ n, P n := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih =>
    by_cases hq : Q
    · exact h1 hq k ih
    · exact h2 (fun q => hq q) k

-- H: []  label: byCases+cases
-- count: 9 = byCases 1 + pos (Exists.elim of h, Exists.intro, h1, P x, R) 5 + neg (h2, ¬R, local R) 3
-- split: R  candidate: yes (the premise of h1)
theorem mixed_split_exists (α : Type) (P Q : α → Prop) (R : Prop) (h : ∃ x, P x) (h1 : ∀ x, P x → R → Q x)
    (h2 : ¬R → ∃ x, Q x) : ∃ x, Q x := by
  by_cases hr : R
  · cases h with
    | intro x hx => exact ⟨x, h1 x hx hr⟩
  · exact h2 (fun r => hr r)

-- H: [Nat.lt_or_ge]  label: byContra+cases
-- count: 10 = byContra 1 + case (Or.elim of Nat.lt_or_ge, inl (hlt, ¬tgt, local P, a < b) 4,
-- inr (hge, ¬tgt, local P, b ≤ a) 4) 9
theorem mixed_contra_lt_or_ge (a b : Nat) (P : Prop) (hlt : ¬P → ¬a < b) (hge : ¬P → ¬b ≤ a) : P := by
  apply Classical.byContradiction
  intro hn
  cases Nat.lt_or_ge a b with
  | inl h => exact hlt (fun p => hn p) h
  | inr h => exact hge (fun p => hn p) h

end MathBench4
