/-
Milestone 9, stage 9c-2 (M9_PLAN 6.10): a benchmark of proofs by listed induction principles and by case analysis
on types with proof fields.

24 goals in three areas, 8 each, in Lean core only. Each goal is a theorem whose statement is the goal (the harness
reads it as a Tier A goal: the theorem's type), with an ordinary Lean proof by `intro`, `induction … using`, `cases`,
`exact` and `rw`, and no `simp`, `omega` or `decide`. Each proof follows the proof the class of 6.10 would find, so
that its hand count can be read off it.

Above each theorem:
- `H`: the lemmas that proof uses (the constants `solve_by_sat` is given). The rewriting steps (`rw`) are the
  generated rules of `rewrite` (substitution, congruence and the equality core), which are not listed;
- `U`: the listed principles (`inductionUsing`), exactly the principles the proof names after `using`. A goal of
  area 3 lists none: its rule is 9c's default case analysis, made possible by `inductionProofFields`;
- `label`: what the proof needs: `induction` alone (a listed principle, or case analysis on a type with a proof
  field), or also `cases` (it eliminates an `∨`, an `∃` or `False`), `rewrite` (it rewrites with an equation), or
  both;
- `count`: the hand count, the number of nodes its proof needs in the class of 6.10, with its breakdown, counted as
  in 9c's benchmark: the rule node counts 1, each case child counts 1 for the clause it applies, and every other node
  counts 1 for its clause: a lemma, a local hypothesis, an induction hypothesis used, a case hypothesis used (from a
  principle's premise without the motive, or from a proof field), a generated rule. It was worked out before any
  9c-2 code; it is a prediction, used to diagnose failures, not a stop rule.

The manifest `eval/m9c2/bench3.jsonl` has one record per goal: key, thm, area, statement, H, U, label, count and its
breakdown. This file and the manifest were committed before any 9c-2 code and are not changed after that commit. No
outcome is pre-registered; N is at most 10.
-/

namespace MathBench3

/-! ## Principles and a structure defined here (used in area 2) -/

/-- Two-step induction: the step uses both predecessors. -/
theorem NatInd.twoStep {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (step : ∀ n, motive n → motive (n + 1) → motive (n + 2)) : ∀ n, motive n := by
  intro n
  have h : ∀ n, motive n ∧ motive (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨zero, one⟩
    | succ k ih => exact ⟨ih.2, step k ih.1 ih.2⟩
  exact (h n).1

/-- Induction by parity: two bases, and a step of two. -/
theorem NatInd.parity {motive : Nat → Prop} (zero : motive 0) (one : motive 1)
    (step : ∀ n, motive n → motive (n + 2)) : ∀ n, motive n := by
  intro n
  have h : ∀ n, motive n ∧ motive (n + 1) := by
    intro n
    induction n with
    | zero => exact ⟨zero, one⟩
    | succ k ih => exact ⟨ih.2, step k ih.1⟩
  exact (h n).1

/-- Induction through the predecessor, with a premise that is not the motive (`0 < n`). -/
theorem NatInd.posInd {motive : Nat → Prop} (zero : motive 0)
    (pos : ∀ n, 0 < n → motive (n - 1) → motive n) : ∀ n, motive n := by
  intro n
  induction n with
  | zero => exact zero
  | succ k ih => exact pos (k + 1) (Nat.succ_pos k) ih

/-- A structure over a list. -/
structure Bag where
  toList : List Nat

/-- A bag from a list (a definition, not the constructor). -/
def Bag.ofList (l : List Nat) : Bag := ⟨l⟩

/-- Induction on a bag, through its constructor: list induction on its field. -/
theorem Bag.induct {motive : Bag → Prop} (nil : motive (Bag.mk []))
    (cons : ∀ a l, motive (Bag.mk l) → motive (Bag.mk (a :: l))) : ∀ b, motive b := by
  intro b
  cases b with
  | mk l =>
    induction l with
    | nil => exact nil
    | cons a l ih => exact cons a l ih

/-- An `inductionOn`-shaped principle: the motive, then the major premise, then one minor through `Bag.ofList`. -/
theorem Bag.inductionOn {motive : Bag → Prop} (b : Bag) (ofList : ∀ l, motive (Bag.ofList l)) : motive b := by
  cases b with
  | mk l => exact ofList l

/-! ## Area 1: strong induction on `Nat` -/

-- H: []  U: [Nat.strongRecOn]  label: induction  count: 4 = strongRecOn 1 + ind (hs, IH at m, hm) 3
theorem strong_basic (P : Nat → Prop) (hs : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih => exact hs n (fun m hm => ih m hm)

-- H: []  U: [Nat.strongRecOn]  label: induction  count: 5 = strongRecOn 1 + ind (hs, IH at f n, hf, h) 4
theorem strong_fun (P : Nat → Prop) (f : Nat → Nat) (hf : ∀ n, 0 < n → f n < n)
    (hs : ∀ n, (0 < n → P (f n)) → P n) : ∀ n, P n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih => exact hs n (fun h => ih (f n) (hf n h))

-- H: [Nat.div_lt_self, Nat.one_lt_two]  U: [Nat.strongRecOn]  label: induction
-- count: 6 = strongRecOn 1 + ind (hs, IH at n / 2, Nat.div_lt_self, h, Nat.one_lt_two) 5
theorem strong_half (P : Nat → Prop) (hs : ∀ n, (0 < n → P (n / 2)) → P n) : ∀ n, P n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih => exact hs n (fun h => ih (n / 2) (Nat.div_lt_self h Nat.one_lt_two))

-- H: []  U: [Nat.strongRecOn]  label: induction  count: 4 = strongRecOn 1 + ind (hs, IH at m and a + 1, hm) 3
theorem strong_gen (P : Nat → Nat → Prop) (hs : ∀ n a, (∀ m, m < n → P m (a + 1)) → P n a) : ∀ n a, P n a := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih => intro a; exact hs n a (fun m hm => ih m hm (a + 1))

-- H: []  U: [Nat.strongRecOn]  label: induction
-- count: 8 = strongRecOn 1 + ind (hs, IH at f n, hf, h, IH at g n, hg, h) 7
theorem strong_two_funs (P : Nat → Prop) (f g : Nat → Nat) (hf : ∀ n, 0 < n → f n < n)
    (hg : ∀ n, 0 < n → g n < n) (hs : ∀ n, (0 < n → P (f n)) → (0 < n → P (g n)) → P n) : ∀ n, P n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih => exact hs n (fun h => ih (f n) (hf n h)) (fun h => ih (g n) (hg n h))

-- H: []  U: [Nat.strongRecOn]  label: induction  count: 5 = strongRecOn 1 + ind (hq, hp, IH at m, hm) 4
theorem strong_mutual (P Q : Nat → Prop) (hp : ∀ n, (∀ m, m < n → Q m) → P n) (hq : ∀ n, P n → Q n) :
    ∀ n, Q n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih => exact hq n (hp n (fun m hm => ih m hm))

-- H: []  U: [Nat.strongRecOn]  label: induction+cases
-- count: 8 = strongRecOn 1 + ind (Or.elim, hz, inl (h0, h) 2, inr (hs, IH at f n, h) 3) 7
theorem strong_cases (P : Nat → Prop) (f : Nat → Nat) (hz : ∀ n, n = 0 ∨ f n < n) (h0 : ∀ n, n = 0 → P n)
    (hs : ∀ n, P (f n) → P n) : ∀ n, P n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases hz n with
    | inl h => exact h0 n h
    | inr h => exact hs n (ih (f n) h)

-- H: []  U: [Nat.caseStrongRecOn]  label: induction
-- count: 5 = caseStrongRecOn 1 + zero (h0) 1 + succ (hs, IH at m, hm) 3
theorem strong_case_succ (P : Nat → Prop) (h0 : P 0) (hs : ∀ n, (∀ m, m ≤ n → P m) → P (Nat.succ n)) :
    ∀ n, P n := by
  intro n
  induction n using Nat.caseStrongRecOn with
  | zero => exact h0
  | ind n ih => exact hs n (fun m hm => ih m hm)

/-! ## Area 2: other listed principles -/

-- H: []  U: [NatInd.twoStep]  label: induction
-- count: 6 = twoStep 1 + zero (h0) 1 + one (h1) 1 + step (hs, IH at n, IH at n + 1) 3
theorem two_step (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (hs : ∀ n, P n → P (n + 1) → P (n + 2)) :
    ∀ n, P n := by
  intro n
  induction n using NatInd.twoStep with
  | zero => exact h0
  | one => exact h1
  | step n ih1 ih2 => exact hs n ih1 ih2

-- H: []  U: [NatInd.twoStep]  label: induction
-- count: 6 = twoStep 1 + zero (h0) 1 + one (h1) 1 + step (hq, hp, IH at n + 1) 3
theorem two_step_alt (P Q : Nat → Prop) (h0 : P 0) (h1 : P 1) (hp : ∀ n, P (n + 1) → Q n)
    (hq : ∀ n, Q n → P (n + 2)) : ∀ n, P n := by
  intro n
  induction n using NatInd.twoStep with
  | zero => exact h0
  | one => exact h1
  | step n _ ih2 => exact hq n (hp n ih2)

-- H: []  U: [NatInd.parity]  label: induction  count: 5 = parity 1 + zero (h0) 1 + one (h1) 1 + step (hs, IH) 2
theorem parity_basic (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (hs : ∀ n, P n → P (n + 2)) : ∀ n, P n := by
  intro n
  induction n using NatInd.parity with
  | zero => exact h0
  | one => exact h1
  | step n ih => exact hs n ih

-- H: []  U: [NatInd.parity]  label: induction
-- count: 5 = parity 1 + zero (h0) 1 + one (h1) 1 + step (hs, IH at m + 1) 2
theorem parity_gen (P : Nat → Nat → Prop) (h0 : ∀ m, P 0 m) (h1 : ∀ m, P 1 m)
    (hs : ∀ n m, P n (m + 1) → P (n + 2) m) : ∀ n m, P n m := by
  intro n
  induction n using NatInd.parity with
  | zero => intro m; exact h0 m
  | one => intro m; exact h1 m
  | step n ih => intro m; exact hs n m (ih (m + 1))

-- H: []  U: [NatInd.posInd]  label: induction
-- count: 5 = posInd 1 + zero (h0) 1 + pos (hs, case hypothesis 0 < n, IH at n - 1) 3
theorem pos_ind (P : Nat → Prop) (h0 : P 0) (hs : ∀ n, 0 < n → P (n - 1) → P n) : ∀ n, P n := by
  intro n
  induction n using NatInd.posInd with
  | zero => exact h0
  | pos n hn ih => exact hs n hn ih

-- H: []  U: [Bag.induct]  label: induction  count: 4 = Bag.induct 1 + nil (h0) 1 + cons (hs, IH) 2
theorem bag_induct (P : Bag → Prop) (h0 : P (Bag.mk [])) (hs : ∀ a l, P (Bag.mk l) → P (Bag.mk (a :: l))) :
    ∀ b, P b := by
  intro b
  induction b using Bag.induct with
  | nil => exact h0
  | cons a l ih => exact hs a l ih

-- H: []  U: [Bag.inductionOn]  label: induction  count: 3 = Bag.inductionOn 1 + ofList (h, hq) 2
theorem bag_of_list (P Q : Bag → Prop) (hq : ∀ l, Q (Bag.ofList l)) (h : ∀ l, Q (Bag.ofList l) → P (Bag.ofList l)) :
    ∀ b, P b := by
  intro b
  induction b using Bag.inductionOn with
  | ofList l => exact h l (hq l)

-- H: []  U: [Fin.induction]  label: induction
-- count: 4 = Fin.induction 1 + zero (h0) 1 + succ (hs, IH at i.castSucc) 2
theorem fin_induction (n : Nat) (P : Fin (n + 1) → Prop) (h0 : P 0) (hs : ∀ i : Fin n, P i.castSucc → P i.succ) :
    ∀ i, P i := by
  intro i
  induction i using Fin.induction with
  | zero => exact h0
  | succ i ih => exact hs i ih

/-! ## Area 3: `Fin`, `Subtype` and `Vector`, through their proof fields -/

-- H: []  U: []  label: induction  count: 3 = cases 1 + mk (hq, isLt) 2
theorem fin_mk (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i := by
  intro i
  cases i with
  | mk v h => exact hq v h

-- H: [Nat.le_of_lt]  U: []  label: induction  count: 5 = cases 1 + mk (hq, isLt, Nat.le_of_lt, isLt) 4
theorem fin_le (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), v ≤ n → Q ⟨v, h⟩) : ∀ i, Q i := by
  intro i
  cases i with
  | mk v h => exact hq v h (Nat.le_of_lt h)

-- H: []  U: []  label: induction  count: 5 = cases on i 1 + mk (cases on j) 1 + mk (hr, isLt of i, isLt of j) 3
theorem fin_two (n : Nat) (R : Fin n → Fin n → Prop) (hr : ∀ (a b : Nat) (ha : a < n) (hb : b < n), R ⟨a, ha⟩ ⟨b, hb⟩) :
    ∀ i j, R i j := by
  intro i
  cases i with
  | mk a ha =>
    intro j
    cases j with
    | mk b hb => exact hr a b ha hb

-- H: [Nat.lt_of_lt_of_le]  U: []  label: induction
-- count: 7 = cases 1 + mk (hq, isLt, hr, Nat.lt_of_lt_of_le, isLt, hnm) 6
theorem fin_widen (n m : Nat) (hnm : n ≤ m) (R : Nat → Prop) (Q : Fin n → Prop)
    (hq : ∀ (v : Nat) (h : v < n), R v → Q ⟨v, h⟩) (hr : ∀ v, v < m → R v) : ∀ i, Q i := by
  intro i
  cases i with
  | mk v h => exact hq v h (hr v (Nat.lt_of_lt_of_le h hnm))

-- H: []  U: []  label: induction  count: 3 = cases 1 + mk (hq, property) 2
theorem subtype_mk (p : Nat → Prop) (Q : Subtype p → Prop) (hq : ∀ (x : Nat) (h : p x), Q ⟨x, h⟩) : ∀ s, Q s := by
  intro s
  cases s with
  | mk x h => exact hq x h

-- H: []  U: []  label: induction  count: 5 = cases 1 + mk (hq, property, hpq, property) 4
theorem subtype_weaken (p q : Nat → Prop) (hpq : ∀ x, p x → q x) (Q : Subtype p → Prop)
    (hq : ∀ (x : Nat) (h : p x), q x → Q ⟨x, h⟩) : ∀ s, Q s := by
  intro s
  cases s with
  | mk x h => exact hq x h (hpq x h)

-- H: []  U: []  label: induction  count: 3 = cases 1 + mk (hp, size_toArray) 2
theorem vector_size (α : Type) (n : Nat) (P : Nat → Prop) (hp : ∀ (a : Array α) (m : Nat), a.size = m → P m) :
    ∀ _ : Vector α n, P n := by
  intro v
  cases v with
  | mk a h => exact hp a n h

-- H: []  U: []  label: induction+rewrite
-- count: 5 = cases 1 + mk (substitution, Eq.symm, size_toArray, hp) 4
theorem vector_rewrite (α : Type) (n : Nat) (P : Nat → Prop) (hp : ∀ a : Array α, P a.size) :
    ∀ _ : Vector α n, P n := by
  intro v
  cases v with
  | mk a h => rw [← h]; exact hp a

end MathBench3
