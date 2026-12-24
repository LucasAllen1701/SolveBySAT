/-
Milestone 8a (M8_PLAN.md §2.3): hand examples for the rewriting probe's rule generator
(`Test/M8Rules.lean`). Each example generates the rules for its goal (built with `addDecl`, so the
kernel checks each one) and runs the unchanged `solve_by_sat` with H as in §2.3
(`solve_by_sat_probe`), at its minimal N, with the minimality check at N − 1.

- P1: congruence, `a = b → f a = f b`.
- P2: substitution under a function, `h : x = y ⊢ P (f x) → P (f y)`.
- P3: `(¬ a ≤ b) = (b < a)` from `Nat.not_le`, through its `propext` equation (amendment 4.1).
- P4: `Q (¬ a ≤ b) → Q (b < a)`, through a substitution rule at a `Prop` position.
- P5: `A ∧ B` from `hA : A`, `h : B ↔ C`, `hC : C`, with no rules at all.
The pilot's P3 and P4 (`↔` rules, rejected by the compiler) are replaced: amendment 4.1 removed them.
Messages that the probe tactic logs about rejected rules (`Iff`'s own substitution rules, whose
`↔` head splits into variable heads) are not part of what these examples check, so P4's minimality
check matches errors only.
-/
import Test.M8Rules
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

set_option Elab.async false   -- the rules are top-level declarations added during the proof

axiom f : Nat → Nat
axiom P : Nat → Prop

/-! ## P1 -/

theorem P1 : ∀ a b : Nat, a = b → f a = f b := by solve_by_sat_probe [] (nodes := 2)

/-- info: theorem P1 : ∀ (a b : Nat), a = b → f a = f b :=
fun a b a_1 => _probe.f.congr.«0» a b a_1 -/
#guard_msgs in
#print P1

/-- error: solve_by_sat: no proof with at most 1 nodes exists in the class -/
#guard_msgs in
example : ∀ a b : Nat, a = b → f a = f b := by solve_by_sat_probe [] (nodes := 1)

/-! ## P2 -/

-- the term printed below is the one the milestone 8 flags off find; with R1 the CNF differs and
-- another 5-node proof can come first (8c-1), so P2 is pinned, and the example after the print
-- proves it in whatever setting the suite runs
set_option solve_by_sat.nodeBounds false in
set_option solve_by_sat.exclusivePairs false in
theorem P2 (x y : Nat) (h : x = y) : P (f x) → P (f y) := by solve_by_sat_probe [] (nodes := 5)

/-- info: theorem P2 : ∀ (x y : Nat), x = y → P (f x) → P (f y) :=
fun x y h a => _probe.P.subst.«0» (f y) (f x) (_probe.f.congr.«0» y x (Eq.symm h)) a -/
#guard_msgs in
#print P2

example (x y : Nat) (h : x = y) : P (f x) → P (f y) := by solve_by_sat_probe [] (nodes := 5)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (x y : Nat) (h : x = y) : P (f x) → P (f y) := by solve_by_sat_probe [] (nodes := 4)

/-! ## P3, P4, P5 (M8_PLAN amendment 4.1 decision 5; P3 and P4 replace the `↔` examples)

P3: an equation between propositions from an `↔` lemma, through its `propext` equation.
P4: a substitution rule at a `Prop` position (`=` since amendment 4.1), with the `propext` equation
turned round by `Eq.symm`.
P5: rewriting with a local `↔` under a connective of the goal needs no rule: `And.intro` and the
built-in `Iff.mpr` of the hypothesis are already in the class. -/

axiom Q : Prop → Prop

-- 9a-1: P3's and P4's exact guards are pinned to `iffEq` off (their setting in 8a). With `iffEq` on
-- the compiler's own `propext` paths compete with the probe's rules (twins below, after P4).
set_option solve_by_sat.iffEq false in
theorem P3 (a b : Nat) : (¬ a ≤ b) = (b < a) := by solve_by_sat_probe [Nat.not_le] (nodes := 1)

/-- info: theorem P3 : ∀ (a b : Nat), (¬a ≤ b) = (b < a) :=
fun a b => _probe.Nat.not_le.propext.root -/
#guard_msgs in
#print P3

-- P3's minimal N is 1, so there is no smaller N to check. Its rule is the `propext` equation:
/-- info: @_probe.Nat.not_le.propext.root : ∀ {a b : Nat}, (¬a ≤ b) = (b < a) -/
#guard_msgs in
#check @«_probe».Nat.not_le.propext.root

set_option solve_by_sat.iffEq false in
theorem P4 (a b : Nat) : Q (¬ a ≤ b) → Q (b < a) := by solve_by_sat_probe [Nat.not_le] (nodes := 4)

/-- info: theorem P4 : ∀ (a b : Nat), Q ¬a ≤ b → Q (b < a) :=
fun a b a_1 => _probe.Q.subst.«0» (b < a) (a ≤ b → False) (Eq.symm _probe.Nat.not_le.propext.root) a_1 -/
#guard_msgs in
#print P4

/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs (error, drop info) in
set_option solve_by_sat.iffEq false in
example (a b : Nat) : Q (¬ a ≤ b) → Q (b < a) := by solve_by_sat_probe [Nat.not_le] (nodes := 3)

-- 9a-1 twins, with `iffEq` on (M9_PLAN 2.2): P3 is still proved at N = 1. P4's minimal N becomes 3:
-- the path `Nat.not_le.propext_symm` gives `(b < a) = (¬ a ≤ b)` in one node, where 8a needed
-- `Eq.symm` of the probe's equation (the saving of the three N = 2 goals of the 8a table).
set_option solve_by_sat.iffEq true in
example (a b : Nat) : (¬ a ≤ b) = (b < a) := by solve_by_sat_probe [Nat.not_le] (nodes := 1)

set_option solve_by_sat.iffEq true in
example (a b : Nat) : Q (¬ a ≤ b) → Q (b < a) := by solve_by_sat_probe [Nat.not_le] (nodes := 3)

/-- error: solve_by_sat: no proof with at most 2 nodes exists in the class -/
#guard_msgs (error, drop info) in
set_option solve_by_sat.iffEq true in
example (a b : Nat) : Q (¬ a ≤ b) → Q (b < a) := by solve_by_sat_probe [Nat.not_le] (nodes := 2)

theorem P5 (A B C : Prop) (hA : A) (h : B ↔ C) (hC : C) : A ∧ B := by solve_by_sat [] (nodes := 4)

/-- info: theorem P5 : ∀ (A B C : Prop), A → (B ↔ C) → C → A ∧ B :=
fun A B C hA h hC => ⟨hA, h.mpr hC⟩ -/
#guard_msgs in
#print P5

/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
example (A B C : Prop) (hA : A) (h : B ↔ C) (hC : C) : A ∧ B := by solve_by_sat [] (nodes := 3)
