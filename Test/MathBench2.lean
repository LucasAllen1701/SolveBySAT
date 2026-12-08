/-
Milestone 9, stage 9c (M9_PLAN 6.8): a benchmark of inductive proofs.

40 goals in five areas, 8 each, in Lean core only. Each goal is a theorem whose statement is the goal (the
harness reads it as a Tier A goal: the theorem's type), with an ordinary Lean proof by `intro`, `induction`,
`cases`, `exact`, `apply`, `constructor` and `rw`, and no `simp`, `omega` or `decide`. Each proof follows the
proof the class of 6.8 would find, so that its hand count can be read off it.

Above each theorem:
- `H`: the lemmas that proof uses (the constants `solve_by_sat` is given). `Eq.refl`, `Eq.trans` and `Eq.symm`
  are listed when the proof uses them as ordinary clauses; the rewriting steps (`rw`) are the generated rules of
  `rewrite` (substitution, congruence and the equality core), which are not listed;
- `label`: what the proof needs: `induction` alone (case analysis or structural induction on a data binder of
  the goal), or also `cases` (it eliminates an `∨`, an `∃` or `False`), `rewrite` (it rewrites with an
  equation), or both;
- `count`: the hand count, the number of nodes its proof needs in the class of 6.8, with its breakdown. The
  induction or case-analysis node counts 1, each case child counts 1 for the clause it applies, and an induction
  hypothesis used counts 1. It was worked out before any 9c code; it is a prediction, used to diagnose failures,
  not a stop rule.

The manifest `eval/m9c/bench2.jsonl` has one record per goal: key, thm, area, statement, H, label, count and
its breakdown. This file and the manifest were committed before any 9c code and are not changed after that
commit. No outcome is pre-registered; N is at most 10.
-/

namespace MathBench2

/-! ## User-defined types (used in area 5) -/

/-- A `Nat`-like type. -/
inductive MyNat where
  | z : MyNat
  | s : MyNat → MyNat

/-- Addition on `MyNat`, by recursion on the second argument. -/
def MyNat.add : MyNat → MyNat → MyNat
  | n, .z => n
  | n, .s m => .s (MyNat.add n m)

theorem MyNat.add_z (n : MyNat) : MyNat.add n .z = n := rfl

theorem MyNat.add_s (n m : MyNat) : MyNat.add n (.s m) = .s (MyNat.add n m) := rfl

/-- A small binary tree with `Nat` labels. -/
inductive Tree where
  | leaf : Tree
  | node : Tree → Nat → Tree → Tree

/-- A structure to destructure. -/
structure Pt where
  x : Nat
  y : Nat

/-! ## Area 1: case analysis on `Nat`, `Bool` and `Option`, with no recursion -/

-- H: [Eq.refl]  label: induction  count: 6 = cases 1 + zero (Or.inl, Eq.refl) 2 + succ (Or.inr, Exists.intro, Eq.refl) 3
theorem cases_nat_zero_or_succ : ∀ n : Nat, n = 0 ∨ ∃ k, n = k + 1 := by
  intro n
  cases n with
  | zero => exact Or.inl (Eq.refl 0)
  | succ k => exact Or.inr ⟨k, Eq.refl (k + 1)⟩

-- H: []  label: induction  count: 3 = cases 1 + false (hf) 1 + true (ht) 1
theorem cases_bool (P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b := by
  intro b
  cases b with
  | false => exact hf
  | true => exact ht

-- H: [Eq.refl]  label: induction  count: 5 = cases 1 + false (Or.inr, Eq.refl) 2 + true (Or.inl, Eq.refl) 2
theorem cases_bool_eq : ∀ b : Bool, b = true ∨ b = false := by
  intro b
  cases b with
  | false => exact Or.inr (Eq.refl false)
  | true => exact Or.inl (Eq.refl true)

-- H: []  label: induction  count: 3 = cases 1 + none (h0) 1 + some (h1) 1
theorem cases_option {α : Type} (P : Option α → Prop) (h0 : P none) (h1 : ∀ a, P (some a)) :
    ∀ o : Option α, P o := by
  intro o
  cases o with
  | none => exact h0
  | some a => exact h1 a

-- H: [Eq.refl]  label: induction  count: 6 = cases 1 + none (Or.inl, Eq.refl) 2 + some (Or.inr, Exists.intro, Eq.refl) 3
theorem cases_option_none_or_some {α : Type} : ∀ o : Option α, o = none ∨ ∃ a, o = some a := by
  intro o
  cases o with
  | none => exact Or.inl (Eq.refl none)
  | some a => exact Or.inr ⟨a, Eq.refl (some a)⟩

-- H: [Nat.add_one_pos, Eq.refl]  label: induction+cases
-- count: 5 = cases 1 + zero (False.elim, h, Eq.refl) 3 + succ (Nat.add_one_pos) 1
theorem cases_nat_pos_of_ne_zero : ∀ n : Nat, n ≠ 0 → 0 < n := by
  intro n
  cases n with
  | zero => intro h; exact False.elim (h (Eq.refl 0))
  | succ k => intro _; exact Nat.add_one_pos k

-- H: [Bool.not_false, Bool.not_true]  label: induction+rewrite
-- count: 7 = cases 1 + false (subst, Bool.not_false, Bool.not_true) 3 + true (subst, Bool.not_true, Bool.not_false) 3
theorem cases_bool_not_not : ∀ b : Bool, (!(!b)) = b := by
  intro b
  cases b with
  | false => rw [Bool.not_false]; exact Bool.not_true
  | true => rw [Bool.not_true]; exact Bool.not_false

-- H: [Eq.refl]  label: induction+cases
-- count: 6 = cases 1 + none (False.elim, h, Eq.refl) 3 + some (Exists.intro, Eq.refl) 2
theorem cases_option_ne_none {α : Type} : ∀ o : Option α, o ≠ none → ∃ a, o = some a := by
  intro o
  cases o with
  | none => intro h; exact False.elim (h (Eq.refl none))
  | some a => intro _; exact ⟨a, Eq.refl (some a)⟩

/-! ## Area 2: induction on `Nat`, with listed lemmas -/

-- H: []  label: induction  count: 4 = induction 1 + zero (h0) 1 + succ (hs, IH) 2
theorem nat_ind (P : Nat → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih => exact hs k ih

-- H: [Nat.add_zero, Nat.add_assoc]  label: induction+rewrite
-- count: 7 = induction 1 + zero (Nat.add_zero) 1 + succ (Eq.trans, Eq.symm, Nat.add_assoc, congruence, IH) 5
theorem nat_zero_add : ∀ n : Nat, 0 + n = n := by
  intro n
  induction n with
  | zero => exact Nat.add_zero 0
  | succ k ih => rw [← Nat.add_assoc, ih]

-- H: [Eq.trans]  label: induction  count: 5 = induction 1 + zero (h0) 1 + succ (Eq.trans, hs, IH) 3
theorem nat_const (f : Nat → Nat) (h0 : f 0 = 0) (hs : ∀ k, f (k + 1) = f k) : ∀ n, f n = 0 := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih => exact Eq.trans (hs k) ih

-- H: [Nat.le_refl, Nat.le_trans]  label: induction
-- count: 5 = induction 1 + zero (Nat.le_refl) 1 + succ (Nat.le_trans, IH, hmono) 3
theorem nat_mono (f : Nat → Nat) (hmono : ∀ k, f k ≤ f (k + 1)) : ∀ n, f 0 ≤ f n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl (f 0)
  | succ k ih => exact Nat.le_trans ih (hmono k)

-- H: [Nat.le_refl, Nat.le_trans, Nat.le_of_lt]  label: induction
-- count: 6 = induction 1 + zero (Nat.le_refl) 1 + succ (Nat.le_trans, IH, Nat.le_of_lt, hg) 4
theorem nat_strict_mono (g : Nat → Nat) (hg : ∀ k, g k < g (k + 1)) : ∀ n, g 0 ≤ g n := by
  intro n
  induction n with
  | zero => exact Nat.le_refl (g 0)
  | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (hg k))

-- H: []  label: induction  count: 5 = induction 1 + zero (h0) 1 + succ (hq, hp, IH) 3
theorem nat_alternate (P Q : Nat → Prop) (h0 : P 0) (hp : ∀ k, P k → Q k) (hq : ∀ k, Q k → P (k + 1)) :
    ∀ n, P n := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih => exact hq k (hp k ih)

-- H: [Nat.mul_zero, Nat.mul_add_one, Nat.add_zero, Eq.trans]  label: induction
-- count: 7 = induction 1 + zero (Nat.mul_zero) 1 + succ (Eq.trans, Nat.mul_add_one, Eq.trans, Nat.add_zero, IH) 5
theorem nat_zero_mul : ∀ n : Nat, 0 * n = 0 := by
  intro n
  induction n with
  | zero => exact Nat.mul_zero 0
  | succ k ih => exact Eq.trans (Nat.mul_add_one 0 k) (Eq.trans (Nat.add_zero (0 * k)) ih)

-- H: [Nat.zero_le, Nat.le_trans, Nat.add_le_add_right]  label: induction
-- count: 6 = induction 1 + zero (Nat.zero_le) 1 + succ (Nat.le_trans, Nat.add_le_add_right, IH, hs) 4
theorem nat_le_self_bound (f : Nat → Nat) (hs : ∀ k, f k + 1 ≤ f (k + 1)) : ∀ n, n ≤ f n := by
  intro n
  induction n with
  | zero => exact Nat.zero_le (f 0)
  | succ k ih => exact Nat.le_trans (Nat.add_le_add_right ih 1) (hs k)

/-! ## Area 3: induction needing a generalised hypothesis -/

-- H: []  label: induction  count: 4 = induction 1 + zero (h0) 1 + succ (hs, IH at m + 1) 2
theorem gen_shift (P : Nat → Nat → Prop) (h0 : ∀ m, P 0 m) (hs : ∀ k m, P k (m + 1) → P (k + 1) m) :
    ∀ n m, P n m := by
  intro n
  induction n with
  | zero => intro m; exact h0 m
  | succ k ih => intro m; exact hs k m (ih (m + 1))

-- H: []  label: induction  count: 4 = induction 1 + zero (h0) 1 + succ (hs, IH at !b) 2
theorem gen_bool (P : Nat → Bool → Prop) (h0 : ∀ b, P 0 b) (hs : ∀ k b, P k (!b) → P (k + 1) b) :
    ∀ n b, P n b := by
  intro n
  induction n with
  | zero => intro b; exact h0 b
  | succ k ih => intro b; exact hs k b (ih (!b))

-- H: []  label: induction  count: 4 = induction 1 + zero (h0) 1 + succ (hs, IH at k :: l) 2
theorem gen_list (P : Nat → List Nat → Prop) (h0 : ∀ l, P 0 l) (hs : ∀ k l, P k (k :: l) → P (k + 1) l) :
    ∀ n l, P n l := by
  intro n
  induction n with
  | zero => intro l; exact h0 l
  | succ k ih => intro l; exact hs k l (ih (k :: l))

-- H: []  label: induction  count: 5 = induction 1 + zero (h0) 1 + succ (hs, IH at m, IH at m + 1) 3
theorem gen_twice (P : Nat → Nat → Prop) (h0 : ∀ m, P 0 m) (hs : ∀ k m, P k m → P k (m + 1) → P (k + 1) m) :
    ∀ n m, P n m := by
  intro n
  induction n with
  | zero => intro m; exact h0 m
  | succ k ih => intro m; exact hs k m (ih m) (ih (m + 1))

-- H: []  label: induction
-- count: 9 = induction 1 + zero (h0, hm) 2 + succ (hs, hq, hm, IH at m + 1, hq, hm) 6
theorem gen_prop (P : Nat → Nat → Prop) (Q : Nat → Prop) (h0 : ∀ m, Q m → P 0 m)
    (hs : ∀ k m, Q (m + 1) → P k (m + 1) → P (k + 1) m) (hq : ∀ m, Q m → Q (m + 1)) :
    ∀ n m, Q m → P n m := by
  intro n
  induction n with
  | zero => intro m hm; exact h0 m hm
  | succ k ih => intro m hm; exact hs k m (hq m hm) (ih (m + 1) (hq m hm))

-- H: []  label: induction  count: 4 = induction 1 + zero (h0) 1 + succ (hs, IH at f a) 2
theorem gen_fun (f : Nat → Nat) (P : Nat → Nat → Prop) (h0 : ∀ a, P 0 a) (hs : ∀ k a, P k (f a) → P (k + 1) a) :
    ∀ n a, P n a := by
  intro n
  induction n with
  | zero => intro a; exact h0 a
  | succ k ih => intro a; exact hs k a (ih (f a))

-- H: []  label: induction  count: 4 = induction 1 + zero (h0) 1 + succ (hs, IH at b a) 2
theorem gen_swap (P : Nat → Nat → Nat → Prop) (h0 : ∀ a b, P 0 a b) (hs : ∀ k a b, P k b a → P (k + 1) a b) :
    ∀ n a b, P n a b := by
  intro n
  induction n with
  | zero => intro a b; exact h0 a b
  | succ k ih => intro a b; exact hs k a b (ih b a)

-- H: [Nat.le_trans]  label: induction
-- count: 7 = induction 1 + zero (h0) 1 + succ (Nat.le_trans, Nat.le_trans, hm, IH at m + 1, hs) 5
theorem gen_le (f : Nat → Nat → Nat) (h0 : ∀ m, m ≤ f 0 m) (hs : ∀ k m, f k (m + 1) ≤ f (k + 1) m)
    (hm : ∀ m, m ≤ m + 1) : ∀ n m, m ≤ f n m := by
  intro n
  induction n with
  | zero => intro m; exact h0 m
  | succ k ih => intro m; exact Nat.le_trans (Nat.le_trans (hm m) (ih (m + 1))) (hs k m)

/-! ## Area 4: lists: `++`, `length`, membership -/

-- H: []  label: induction  count: 4 = induction 1 + nil (h0) 1 + cons (hs, IH) 2
theorem list_ind {α : Type} (P : List α → Prop) (h0 : P []) (hs : ∀ a l, P l → P (a :: l)) : ∀ l, P l := by
  intro l
  induction l with
  | nil => exact h0
  | cons a t ih => exact hs a t ih

-- H: [Eq.refl]  label: induction
-- count: 7 = cases 1 + nil (Or.inl, Eq.refl) 2 + cons (Or.inr, Exists.intro, Exists.intro, Eq.refl) 4
theorem list_nil_or_cons {α : Type} : ∀ l : List α, l = [] ∨ ∃ a t, l = a :: t := by
  intro l
  cases l with
  | nil => exact Or.inl (Eq.refl [])
  | cons a t => exact Or.inr ⟨a, t, Eq.refl (a :: t)⟩

-- H: [List.nil_append, List.cons_append, Eq.trans]  label: induction+rewrite
-- count: 6 = induction 1 + nil (List.nil_append) 1 + cons (Eq.trans, List.cons_append, congruence, IH) 4
theorem list_append_nil {α : Type} : ∀ l : List α, l ++ [] = l := by
  intro l
  induction l with
  | nil => exact List.nil_append []
  | cons a t ih => exact Eq.trans List.cons_append (by rw [ih])

-- H: [List.not_mem_nil, List.cons_ne_nil]  label: induction
-- count: 5 = cases 1 + nil (List.not_mem_nil, hm) 2 + cons (List.cons_ne_nil, hl) 2
theorem list_mem_nil {α : Type} (a : α) : ∀ l : List α, l = [] → a ∈ l → False := by
  intro l
  cases l with
  | nil => intro _ hm; exact List.not_mem_nil hm
  | cons b t => intro hl _; exact List.cons_ne_nil b t hl

-- H: [List.nil_append, List.cons_append, List.mem_cons_of_mem]  label: induction+rewrite
-- count: 8 = induction 1 + nil (substitution, List.nil_append, h) 3 + cons (substitution, List.cons_append,
-- List.mem_cons_of_mem, IH) 4
theorem list_mem_append_right {α : Type} (a : α) (l2 : List α) (h : a ∈ l2) : ∀ l1 : List α, a ∈ l1 ++ l2 := by
  intro l1
  induction l1 with
  | nil => rw [List.nil_append]; exact h
  | cons b t ih => rw [List.cons_append]; exact List.mem_cons_of_mem b ih

-- H: [List.not_mem_nil, List.length_cons, Nat.add_one_pos]  label: induction+cases+rewrite
-- count: 7 = cases 1 + nil (False.elim, List.not_mem_nil, hm) 3 + cons (substitution, List.length_cons,
-- Nat.add_one_pos) 3
theorem list_length_pos_of_mem {α : Type} (a : α) : ∀ l : List α, a ∈ l → 0 < l.length := by
  intro l
  cases l with
  | nil => intro hm; exact False.elim (List.not_mem_nil hm)
  | cons b t => intro _; rw [List.length_cons]; exact Nat.add_one_pos t.length

-- H: []  label: induction  count: 4 = induction 1 + nil (h0) 1 + cons (hs, IH at a :: acc) 2
theorem list_rev_acc {α : Type} (P : List α → List α → Prop) (h0 : ∀ acc, P [] acc)
    (hs : ∀ a l acc, P l (a :: acc) → P (a :: l) acc) : ∀ l acc, P l acc := by
  intro l
  induction l with
  | nil => intro acc; exact h0 acc
  | cons a t ih => intro acc; exact hs a t acc (ih (a :: acc))

-- H: [List.mem_cons_self]  label: induction
-- count: 6 = induction 1 + nil (h0) 1 + cons (hs, hp, List.mem_cons_self, IH) 4
theorem list_forall_mem {α : Type} (P : α → Prop) (Q : List α → Prop) (h0 : Q [])
    (hs : ∀ a l, P a → Q l → Q (a :: l)) (hp : ∀ (a : α) (l : List α), a ∈ l → P a) : ∀ l, Q l := by
  intro l
  induction l with
  | nil => exact h0
  | cons a t ih => exact hs a t (hp a (a :: t) List.mem_cons_self) ih

/-! ## Area 5: user-defined types: a small tree, a `Nat`-like type, and a structure -/

-- H: []  label: induction  count: 4 = induction 1 + z (hz) 1 + s (hs, IH) 2
theorem mynat_ind (P : MyNat → Prop) (hz : P .z) (hs : ∀ n, P n → P (.s n)) : ∀ n, P n := by
  intro n
  induction n with
  | z => exact hz
  | s m ih => exact hs m ih

-- H: [Eq.refl]  label: induction
-- count: 6 = cases 1 + z (Or.inl, Eq.refl) 2 + s (Or.inr, Exists.intro, Eq.refl) 3
theorem mynat_z_or_s : ∀ n : MyNat, n = .z ∨ ∃ m, n = .s m := by
  intro n
  cases n with
  | z => exact Or.inl (Eq.refl MyNat.z)
  | s m => exact Or.inr ⟨m, Eq.refl (MyNat.s m)⟩

-- H: [MyNat.add_z, MyNat.add_s, Eq.trans]  label: induction+rewrite
-- count: 6 = induction 1 + z (MyNat.add_z) 1 + s (Eq.trans, MyNat.add_s, congruence, IH) 4
theorem mynat_z_add : ∀ n : MyNat, MyNat.add .z n = n := by
  intro n
  induction n with
  | z => exact MyNat.add_z MyNat.z
  | s m ih => exact Eq.trans (MyNat.add_s MyNat.z m) (by rw [ih])

-- H: []  label: induction  count: 5 = induction 1 + leaf (hl) 1 + node (hn, IH left, IH right) 3
theorem tree_ind (P : Tree → Prop) (hl : P .leaf) (hn : ∀ l a r, P l → P r → P (.node l a r)) : ∀ t, P t := by
  intro t
  induction t with
  | leaf => exact hl
  | node l a r ihl ihr => exact hn l a r ihl ihr

-- H: [Eq.refl]  label: induction
-- count: 8 = cases 1 + leaf (Or.inl, Eq.refl) 2 + node (Or.inr, Exists.intro ×3, Eq.refl) 5
theorem tree_leaf_or_node : ∀ t : Tree, t = .leaf ∨ ∃ l a r, t = .node l a r := by
  intro t
  cases t with
  | leaf => exact Or.inl (Eq.refl Tree.leaf)
  | node l a r => exact Or.inr ⟨l, a, r, Eq.refl (Tree.node l a r)⟩

-- H: []  label: induction  count: 5 = induction 1 + leaf (hl) 1 + node (hn, IH left at d + 1, IH right at d + 1) 3
theorem tree_depth (P : Tree → Nat → Prop) (hl : ∀ d, P .leaf d)
    (hn : ∀ l a r d, P l (d + 1) → P r (d + 1) → P (.node l a r) d) : ∀ t d, P t d := by
  intro t
  induction t with
  | leaf => intro d; exact hl d
  | node l a r ihl ihr => intro d; exact hn l a r d (ihl (d + 1)) (ihr (d + 1))

-- H: [Eq.refl]  label: induction  count: 4 = cases 1 + mk (Exists.intro, Exists.intro, Eq.refl) 3
theorem pt_eta : ∀ p : Pt, ∃ a b, p = ⟨a, b⟩ := by
  intro p
  cases p with
  | mk a b => exact ⟨a, b, Eq.refl (Pt.mk a b)⟩

-- H: []  label: induction  count: 2 = cases 1 + mk (h) 1
theorem pt_cases (P : Pt → Prop) (h : ∀ a b, P ⟨a, b⟩) : ∀ p, P p := by
  intro p
  cases p with
  | mk a b => exact h a b

end MathBench2
