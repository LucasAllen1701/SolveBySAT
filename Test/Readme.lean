import SolveBySat

import Test.Pin
import Test.M10Util

/-
10b (M10_PLAN 3, 7.2): every ```lean block of README.md, verbatim and in order (checked by `Test/readme_check.py`, in
`run_all.sh`), so that the user guide cannot drift from the code. A block the README shows with its messages (marked
`<!-- readme: output -->` or `<!-- readme: fails -->` there) is checked here by `#guard_msgs` to give exactly that
message, its times replaced by `_ s` (`#norm_msgs`, `Test/M10Util.lean`); a `fails` block must fail with it.

The guide describes the tactic's defaults, so every option is pinned to its default (`Test/Pin.lean`), except
`inductionProofFields`: its default is to be unset and follow `induction` (M9_PLAN 6.14), which a pin cannot express,
and the guide's proof-field example relies on it. The time limit is the default, 60 s; every block takes well under a
second. The feedback lines go to the standard error stream (not checked here: `Test/M10Feedback.lean` does).

Run compiled, as `run_all.sh` does: `lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so
Test/Readme.lean` (or `lake lean Test/Readme.lean`) — success means no errors.
-/

pin_option solve_by_sat.iffEq true
pin_option solve_by_sat.rewrite true
pin_option solve_by_sat.eqTrans true
pin_option solve_by_sat.rewriteTrim true
pin_option solve_by_sat.rewriteLiberal false
pin_option solve_by_sat.rewriteMiddle false
pin_option solve_by_sat.cases true
pin_option solve_by_sat.induction false
pin_option solve_by_sat.inductionUsing ""
pin_option solve_by_sat.byCases false
pin_option solve_by_sat.byContra false
pin_option solve_by_sat.maxNodes 10
pin_option solve_by_sat.timeout 60
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback true
pin_option solve_by_sat.suggest true

-- README.md:88
/--
info: Try these:
  [apply] solve_by_sat [Nat.le_trans] (nodes := 5)
  [apply] exact Nat.le_trans (Nat.le_trans h1 h2) h3
solve_by_sat: summary (N search up to maxNodes = 10, time limit 60 s):
  compiled in _ s: 4 goal positions, 5 clauses
  N = 1: 83 variables, 274 clauses, _ s, no proof
  N = 2: 216 variables, 984 clauses, _ s, no proof
  N = 3: 477 variables, 3.3k clauses, _ s, no proof
  N = 4: 780 variables, 6.9k clauses, _ s, no proof
  N = 5: 1.1k variables, 12.1k clauses, _ s, proof with 5 nodes
  the proof is minimal: no proof with fewer than 5 nodes exists in the class
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat [Nat.le_trans]

-- README.md:116
example (A B C : Prop) : (A → B) → (B → C) → A → C := by
  solve_by_sat

example (A B : Prop) : A ∨ B → B ∨ A := by
  solve_by_sat

-- README.md:209
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n := by
  solve_by_sat (cases := induction)

-- README.md:247
theorem my_le_trans {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := Nat.le_trans h₁ h₂

section
attribute [local solve_by_sat] my_le_trans   -- to the end of the section (or of the file)

example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat
end

-- README.md:278
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n := by
  solve_by_sat!

-- README.md:287
theorem not_not_elim (A : Prop) : ¬¬A → A := by
  solve_by_sat (classical := true)

-- README.md:297
/--
info: 'not_not_elim' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#norm_msgs in
#print axioms not_not_elim

-- README.md:307
theorem or_swap (A B : Prop) : A ∨ B → B ∨ A := by
  solve_by_sat (nodes := 5)

-- README.md:313
/--
info: 'or_swap' does not depend on any axioms
-/
#guard_msgs in
#norm_msgs in
#print axioms or_swap

-- README.md:329
-- a quantified hypothesis
example (P Q : Nat → Prop) (h : ∀ y, P y → Q y) (a : Nat) (ha : P a) : Q a := by
  solve_by_sat

-- reflexivity, from a lemma
example (n : Nat) : n ≤ n := by
  solve_by_sat [Nat.le_refl]

-- connectives in the goal, and projections of a hypothesis
example (A B C : Prop) (h : A ∧ B) (c : C) : B ∧ C := by
  solve_by_sat

-- an existential whose witness is forced by a hypothesis
example (a b : Nat) (h : a ≤ b) : ∃ x, x ≤ b := by
  solve_by_sat

-- a witness built from a listed data constant
example : ∃ n : Nat, n ≤ n := by
  solve_by_sat [Nat.le_refl, Nat.zero]

-- a lemma `A ↔ B` used as an equation (iffEq)
example (a b : Nat) : (¬ a ≤ b) = (b < a) := by
  solve_by_sat [Nat.not_le]

-- a rewriting step under a function (rewrite)
example (a : Nat) : Nat.succ (a + 0) = Nat.succ a := by
  solve_by_sat [Nat.add_zero]

-- case analysis on an ∃ hypothesis, and on False (cases)
example (P Q : Nat → Prop) : (∃ x, P x ∧ Q x) → ∃ x, P x := by
  solve_by_sat

example (A B : Prop) : A → ¬A → B := by
  solve_by_sat

-- strong induction, a listed principle (cases := [Nat.strongRecOn])
example (P : Nat → Prop) (hs : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  solve_by_sat (cases := [Nat.strongRecOn])

-- a proof field: `i : Fin n` is `⟨v, h⟩` with `h : v < n` (cases := induction)
example (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i := by
  solve_by_sat (cases := induction)

-- a case split on a proposition (classical := byCases)
example (A B : Prop) : (A → B) → (¬A → B) → B := by
  solve_by_sat (classical := byCases)

-- README.md:403 and 422, exporting the SAT problem (the files are written in the directory Lean runs in, and removed after)
example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat_export "goal.cnf" [Nat.le_trans] (nodes := 5)
  sorry

-- not in the README: the shell step, `cadical goal.cnf > goal.sol`, with the bundled CaDiCaL
#eval show IO Unit from do
  let out ← IO.Process.output { cmd := ← SolveBySat.findSolver, args := #["goal.cnf"] }
  IO.FS.writeFile "goal.sol" out.stdout

example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat_import "goal.sol" [Nat.le_trans] (nodes := 5)

#eval show IO Unit from do
  IO.FS.removeFile "goal.cnf"
  IO.FS.removeFile "goal.sol"

-- README.md:448, Tips: splitting a chain of rewrites
inductive MyNat where
  | zero : MyNat
  | succ : MyNat → MyNat

namespace MyNat

def add : MyNat → MyNat → MyNat
  | zero, y => y
  | succ x, y => succ (add x y)

theorem add_succ (x y : MyNat) : add y (succ x) = succ (add y x) := by
  induction y with
  | zero => rfl
  | succ n ih => exact congrArg succ ih

example (x y n : MyNat) (ih : add x (add y n) = add (add x y) n) :
    add x (add y (succ n)) = add (add x y) (succ n) := by
  have h : add x (add y (succ n)) = succ (add x (add y n)) := by
    solve_by_sat [add_succ]
  solve_by_sat [add_succ]

end MyNat

-- README.md:494, Tips: your own definitions (10d-fix-4, check Q4)
def MyNat.le (a b : MyNat) : Prop := ∃ c, b = MyNat.add a c

theorem MyNat.le_iff (a b : MyNat) : a.le b ↔ ∃ c, b = MyNat.add a c := Iff.rfl

example (n : MyNat) : n.le (MyNat.add n (MyNat.succ MyNat.zero)) := by
  solve_by_sat [MyNat.le_iff]

-- README.md:506, Tips: constructor facts (10d-fix-4, check Q2)
example (m n : MyNat) (h : MyNat.succ m = MyNat.succ n) : m = n := by
  solve_by_sat [MyNat.succ.inj]

-- README.md:514, Tips: a definition's equations (10d-fix-4, check Q3)
example (x y : MyNat) : MyNat.add (MyNat.succ x) y = MyNat.succ (MyNat.add x y) := by
  solve_by_sat [MyNat.add.eq_2]

-- README.md:522
example (p q : Prop) (h1 : p → q) (h2 : ¬p → q) : q := by
  have h := Classical.em p
  cases h with
  | inl hp => solve_by_sat
  | inr hnp => solve_by_sat

-- README.md:532
example (A B : Prop) (h : ¬B → ¬A) (a : A) : B := by
  apply Classical.byContradiction
  intro hnb
  solve_by_sat

-- README.md:552
/--
error: solve_by_sat: no proof with at most 10 nodes exists in the class
solve_by_sat: summary (N search up to maxNodes = 10, time limit 60 s):
  compiled in _ s: 5 goal positions, 4 clauses
  N = 1: 28 variables, 99 clauses, _ s, no proof
  N = 2: 163 variables, 604 clauses, _ s, no proof
  N = 3: 375 variables, 1.9k clauses, _ s, no proof
  N = 4: 618 variables, 3.8k clauses, _ s, no proof
  N = 5: 889 variables, 6.1k clauses, _ s, no proof
  N = 6: 1.1k variables, 9.0k clauses, _ s, no proof
  N = 7: 1.5k variables, 12.5k clauses, _ s, no proof
  N = 8: 1.9k variables, 16.5k clauses, _ s, no proof
  N = 9: 2.3k variables, 21.2k clauses, _ s, no proof
  N = 10: 2.7k variables, 26.6k clauses, _ s, no proof
  total _ s
-/
#guard_msgs in
#norm_msgs in
example : 2 + 2 = 4 := by
  solve_by_sat

-- README.md:597
/--
error: solve_by_sat: Nat is a type former (its result type is a Sort), neither a proof nor a data constant
-/
#guard_msgs in
#norm_msgs in
example (n : Nat) : n ≤ n := by
  solve_by_sat [Nat.le_refl, Nat]

