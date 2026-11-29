/-
Milestone 9b (M9_PLAN 5.3): a benchmark of mathematical proofs.

40 goals in five areas, 8 each, stated as a mathematician would state them, in Lean core and
`Std` only. Each goal is a theorem whose statement is the goal (the harness reads it as a
Tier A goal: the theorem's type), with an ordinary Lean proof by `intro`, `rcases`/`obtain`,
`exact`, `apply`, `constructor` and `rw`, and no computation (`decide`, `simp`, `omega`).

Above each theorem:
- `H`: the lemmas that proof uses (the constants `solve_by_sat` is given);
- `label`: what the proof needs beyond SPEC 2.2's class: `cases` (it eliminates an `∨`, an `∃`
  or `False`: `rcases`/`obtain` on `∨` or `∃`, `absurd`), `rewrite` (it rewrites with an
  equation), `both`, or `neither`. Projections of `∧` and `↔` (`.1`, `.mp`, `.mpr`) are in
  SPEC 2.2's class and count for neither.

The manifest `eval/m9b/bench.jsonl` has one record per goal: key, area, statement, H, label.
This file and the manifest were committed before any 9b code; they are not changed after
that commit except as a recorded deviation (the 9b prompt, step 3). No outcome is
pre-registered; N is at most 10.
-/

namespace MathBench

/-! ## Area 1: propositional and first-order logic -/

-- H: []  label: cases
theorem logic_or_comm (p q : Prop) : p ∨ q → q ∨ p := by
  intro h
  rcases h with hp | hq
  · exact Or.inr hp
  · exact Or.inl hq

-- H: []  label: cases
theorem logic_and_or_distrib (p q r : Prop) : p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r) := by
  intro h
  rcases h.2 with hq | hr
  · exact Or.inl ⟨h.1, hq⟩
  · exact Or.inr ⟨h.1, hr⟩

-- H: []  label: cases
theorem logic_disj_syllogism (p q : Prop) : p ∨ q → ¬p → q := by
  intro h hnp
  rcases h with hp | hq
  · exact absurd hp hnp
  · exact hq

-- H: []  label: cases
theorem logic_ex_falso (p q : Prop) : p → ¬p → q := by
  intro hp hnp
  exact absurd hp hnp

-- H: []  label: neither
theorem logic_contrapositive (p q : Prop) : (p → q) → ¬q → ¬p := by
  intro hpq hnq hp
  exact hnq (hpq hp)

-- H: []  label: cases
theorem logic_exists_and {α : Type} (P Q : α → Prop) :
    (∃ x, P x ∧ Q x) → (∃ x, P x) ∧ (∃ x, Q x) := by
  intro h
  obtain ⟨x, hx⟩ := h
  constructor
  · exact ⟨x, hx.1⟩
  · exact ⟨x, hx.2⟩

-- H: []  label: cases
theorem logic_exists_forall {α β : Type} (R : α → β → Prop) :
    (∃ x, ∀ y, R x y) → ∀ y, ∃ x, R x y := by
  intro h y
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx y⟩

-- H: []  label: cases
theorem logic_not_exists {α : Type} (P : α → Prop) : (∀ x, ¬P x) → ¬∃ x, P x := by
  intro h hex
  obtain ⟨x, hx⟩ := hex
  exact h x hx

/-! ## Area 2: orders on `Nat` and `Int` -/

-- H: [Nat.lt_or_ge]  label: cases
theorem order_le_or_lt (a b : Nat) : a ≤ b ∨ b < a := by
  rcases Nat.lt_or_ge b a with h | h
  · exact Or.inr h
  · exact Or.inl h

-- H: [Nat.lt_trichotomy]  label: cases
theorem order_ne_lt_or_gt (a b : Nat) : a ≠ b → a < b ∨ b < a := by
  intro hne
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact Or.inl h
  · exact absurd h hne
  · exact Or.inr h

-- H: []  label: both
theorem order_le_of_eq_or_eq (a b c : Nat) : a ≤ c → b ≤ c → ∀ x, (x = a ∨ x = b) → x ≤ c := by
  intro ha hb x hx
  rcases hx with h | h
  · rw [h]
    exact ha
  · rw [h]
    exact hb

-- H: []  label: rewrite
theorem order_le_of_eq_of_le (a b c : Nat) : a = b → b ≤ c → a ≤ c := by
  intro hab hbc
  rw [hab]
  exact hbc

-- H: [Nat.lt_irrefl, Nat.lt_of_lt_of_le]  label: neither
theorem order_not_le_of_lt (m n : Nat) : m < n → ¬n ≤ m := by
  intro h1 h2
  exact Nat.lt_irrefl m (Nat.lt_of_lt_of_le h1 h2)

-- H: [Int.le_total, Int.le_refl]  label: cases
theorem order_upper_bound (a b : Int) : ∃ c, a ≤ c ∧ b ≤ c := by
  rcases Int.le_total a b with h | h
  · exact ⟨b, h, Int.le_refl b⟩
  · exact ⟨a, Int.le_refl a, h⟩

-- H: [Int.lt_trichotomy]  label: cases
theorem order_eq_of_not_lt (a b : Int) : ¬a < b → ¬b < a → a = b := by
  intro h1 h2
  rcases Int.lt_trichotomy a b with h | h | h
  · exact absurd h h1
  · exact h
  · exact absurd h h2

-- H: [Nat.eq_or_lt_of_le, Nat.le_refl]  label: both
theorem order_ge_or_lt_of_le (a b : Nat) : a ≤ b → b ≤ a ∨ a < b := by
  intro h
  rcases Nat.eq_or_lt_of_le h with h | h
  · rw [h]
    exact Or.inl (Nat.le_refl b)
  · exact Or.inr h

/-! ## Area 3: divisibility and parity, with explicit `∃` -/

-- H: [Nat.mul_assoc]  label: both
theorem div_trans (a b c : Nat) : (∃ k, b = a * k) → (∃ l, c = b * l) → ∃ m, c = a * m := by
  intro hab hbc
  obtain ⟨k, hk⟩ := hab
  obtain ⟨l, hl⟩ := hbc
  exact ⟨k * l, by rw [hl, hk, Nat.mul_assoc]⟩

-- H: [Nat.mul_one]  label: rewrite
theorem div_refl (a : Nat) : ∃ k, a = a * k := by
  exact ⟨1, by rw [Nat.mul_one]⟩

-- H: [Nat.mul_add]  label: both
theorem div_add (a m n : Nat) : (∃ k, m = a * k) → (∃ l, n = a * l) → ∃ j, m + n = a * j := by
  intro hm hn
  obtain ⟨k, hk⟩ := hm
  obtain ⟨l, hl⟩ := hn
  exact ⟨k + l, by rw [hk, hl, Nat.mul_add]⟩

-- H: [Nat.mul_assoc]  label: both
theorem div_mul_right (a b c : Nat) : (∃ k, b = a * k) → ∃ j, b * c = a * j := by
  intro h
  obtain ⟨k, hk⟩ := h
  exact ⟨k * c, by rw [hk, Nat.mul_assoc]⟩

-- H: [Nat.mul_left_comm]  label: both
theorem div_mul_left (a b c : Nat) : (∃ k, b = a * k) → ∃ j, c * b = a * j := by
  intro h
  obtain ⟨k, hk⟩ := h
  exact ⟨c * k, by rw [hk, Nat.mul_left_comm]⟩

-- H: [Nat.mul_assoc, Nat.mul_left_comm]  label: both
theorem div_mul_of_or (a m n : Nat) :
    (∃ k, m = a * k) ∨ (∃ k, n = a * k) → ∃ j, m * n = a * j := by
  intro h
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * n, by rw [hk, Nat.mul_assoc]⟩
  · exact ⟨m * k, by rw [hk, Nat.mul_left_comm]⟩

-- H: [Nat.add_add_add_comm]  label: both
theorem parity_even_add (m n : Nat) :
    (∃ k, m = k + k) → (∃ l, n = l + l) → ∃ j, m + n = j + j := by
  intro hm hn
  obtain ⟨k, hk⟩ := hm
  obtain ⟨l, hl⟩ := hn
  exact ⟨k + l, by rw [hk, hl, Nat.add_add_add_comm]⟩

-- H: [Nat.mul_assoc]  label: both
theorem parity_even_mul (m n : Nat) : (∃ k, m = 2 * k) → ∃ j, m * n = 2 * j := by
  intro h
  obtain ⟨k, hk⟩ := h
  exact ⟨k * n, by rw [hk, Nat.mul_assoc]⟩

/-! ## Area 4: sets as predicates `α → Prop`, with union, intersection and subset written out -/

-- H: []  label: neither
theorem set_subset_trans {α : Type} (A B C : α → Prop) :
    (∀ x, A x → B x) → (∀ x, B x → C x) → ∀ x, A x → C x := by
  intro hab hbc x hx
  exact hbc x (hab x hx)

-- H: []  label: cases
theorem set_union_subset {α : Type} (A B C : α → Prop) :
    (∀ x, A x → C x) → (∀ x, B x → C x) → ∀ x, A x ∨ B x → C x := by
  intro hac hbc x hx
  rcases hx with h | h
  · exact hac x h
  · exact hbc x h

-- H: []  label: neither
theorem set_subset_inter {α : Type} (A B C : α → Prop) :
    (∀ x, C x → A x) → (∀ x, C x → B x) → ∀ x, C x → A x ∧ B x := by
  intro hca hcb x hx
  exact ⟨hca x hx, hcb x hx⟩

-- H: []  label: cases
theorem set_union_mono {α : Type} (A B C : α → Prop) :
    (∀ x, A x → B x) → ∀ x, A x ∨ C x → B x ∨ C x := by
  intro hab x hx
  rcases hx with h | h
  · exact Or.inl (hab x h)
  · exact Or.inr h

-- H: []  label: cases
theorem set_union_inter_distrib {α : Type} (A B C : α → Prop) :
    ∀ x, A x ∨ (B x ∧ C x) → (A x ∨ B x) ∧ (A x ∨ C x) := by
  intro x hx
  rcases hx with h | h
  · exact ⟨Or.inl h, Or.inl h⟩
  · exact ⟨Or.inr h.1, Or.inr h.2⟩

-- H: []  label: neither
theorem set_compl_subset {α : Type} (A B : α → Prop) :
    (∀ x, A x → B x) → ∀ x, ¬B x → ¬A x := by
  intro hab x hnb ha
  exact hnb (hab x ha)

-- H: []  label: cases
theorem set_empty_subset {α : Type} (A B : α → Prop) : (∀ x, ¬A x) → ∀ x, A x → B x := by
  intro h x hx
  exact absurd hx (h x)

-- H: []  label: cases
theorem set_nonempty_mono {α : Type} (A B : α → Prop) :
    (∀ x, A x → B x) → (∃ x, A x) → ∃ x, B x := by
  intro hab h
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hab x hx⟩

/-! ## Area 5: lists, through `↔` lemmas -/

-- H: [List.mem_append]  label: neither
theorem list_mem_append_left {α : Type} (a : α) (l₁ l₂ : List α) : a ∈ l₁ → a ∈ l₁ ++ l₂ := by
  intro h
  exact List.mem_append.mpr (Or.inl h)

-- H: [List.mem_append]  label: cases
theorem list_mem_append_comm {α : Type} (a : α) (l₁ l₂ : List α) :
    a ∈ l₁ ++ l₂ → a ∈ l₂ ++ l₁ := by
  intro h
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append.mpr (Or.inr h)
  · exact List.mem_append.mpr (Or.inl h)

-- H: [List.mem_cons]  label: cases
theorem list_mem_of_mem_cons_of_ne {α : Type} (a b : α) (l : List α) :
    a ∈ b :: l → a ≠ b → a ∈ l := by
  intro h hne
  rcases List.mem_cons.mp h with h | h
  · exact absurd h hne
  · exact h

-- H: [List.mem_cons]  label: cases
theorem list_cons_subset_cons {α : Type} (a : α) (l₁ l₂ : List α) :
    (∀ x, x ∈ l₁ → x ∈ l₂) → ∀ x, x ∈ a :: l₁ → x ∈ a :: l₂ := by
  intro hsub x hx
  rcases List.mem_cons.mp hx with h | h
  · exact List.mem_cons.mpr (Or.inl h)
  · exact List.mem_cons.mpr (Or.inr (hsub x h))

-- H: [List.mem_append, List.mem_reverse]  label: neither
theorem list_mem_reverse_append {α : Type} (a : α) (l₁ l₂ : List α) :
    a ∈ (l₁ ++ l₂).reverse → a ∈ l₁ ∨ a ∈ l₂ := by
  intro h
  exact List.mem_append.mp (List.mem_reverse.mp h)

-- H: [List.mem_map]  label: cases
theorem list_mem_map_of_forall {α β : Type} (P : α → Prop) (f : α → β) (l : List α) :
    (∀ x, x ∈ l → P x) → ∀ y, y ∈ l.map f → ∃ x, P x ∧ f x = y := by
  intro h y hy
  obtain ⟨x, hx, hxy⟩ := List.mem_map.mp hy
  exact ⟨x, h x hx, hxy⟩

-- H: [List.mem_cons]  label: both
theorem list_forall_mem_cons {α : Type} (P : α → Prop) (a : α) (l : List α) :
    P a → (∀ x, x ∈ l → P x) → ∀ x, x ∈ a :: l → P x := by
  intro ha hl x hx
  rcases List.mem_cons.mp hx with h | h
  · rw [h]
    exact ha
  · exact hl x h

-- H: [List.mem_singleton]  label: rewrite
theorem list_mem_singleton {α : Type} (P : α → Prop) (a b : α) : a ∈ [b] → P b → P a := by
  intro h hp
  rw [List.mem_singleton.mp h]
  exact hp

end MathBench
