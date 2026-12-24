/-
Milestone 9c-2, the fix of M9_PLAN 6.11: case hypotheses go through SPEC 4.1's preprocessing, and instance binders get
no case analysis on their proof fields.

During 9c-2's evaluation, a case hypothesis compiled from a constructor's type (a proof field, with
`inductionProofFields`) kept `Ne` unfolded only in the rewrite rule made for it, and `installRule`'s shape check raised
an internal error (`Lean.Grind.Field.zpow_add_one`, through the instance binder `inst : Lean.Grind.Field α`). The fix:
the case hypotheses of proof fields and of listed principles' minor premises, and a listed principle's induction
hypotheses, are preprocessed before they are split and compiled, like every other clause (6.11, decision 1); a binder
whose type is a class gets no rule through its proof fields (decision 2).

The tests, each kernel-checked at its least N (with the bounds model check) and failing at N − 1:
- a proof field `cancel : val ≠ 0 → val * inv = 1` (`≠` in a premise, so a target of the rewrite selection), whose
  equation the proof rewrites with: no proof without `rewrite`, or without `inductionProofFields`;
- a listed principle whose minor premise has `n + 1 ≠ 0 → n + 1 - 1 = n`, used the same way;
- the mutation check `noPreprocess` (testing option `solve_by_sat.inductionUsingMutant`): the proof-field test raises
  the internal error of the stop; the listed-premise test loses its proof;
- an instance of a class with a proof field gets no rule, and `verbose` says why.

Run: `lake env lean Test/M9c2Fix.lean` — success means no errors.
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

namespace M9c2Fix

/-- A structure with two data fields and a proof field with `≠` in its premise. -/
structure Recip where
  val : Nat
  inv : Nat
  cancel : val ≠ 0 → val * inv = 1

/-- A principle whose minor premise has a premise with `≠`. -/
theorem recip_ind {motive : Nat → Prop} (zero : motive 0)
    (step : ∀ n, (n + 1 ≠ 0 → n + 1 - 1 = n) → motive (n + 1)) : ∀ n, motive n := by
  intro n
  cases n with
  | zero => exact zero
  | succ k => exact step k (fun _ => Nat.add_sub_cancel k 1)

/-- A class with a data field and a proof field. -/
class Pointed (α : Type) where
  pt : α
  pt_eq : pt = pt

section fix
set_option solve_by_sat.checkBounds true
set_option maxHeartbeats 0

/-! ### A proof field with `≠`, and a rewrite with its equation -/

theorem fix_field (P : Recip → Prop) (Q : Nat → Prop) (h1 : Q 1)
    (hp : ∀ v i c, ((v = 0 → False) → Q (v * i)) → P ⟨v, i, c⟩) : ∀ x, P x := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 10)

/-- error: solve_by_sat: no proof with at most 9 nodes exists in the class -/
#guard_msgs in
example (P : Recip → Prop) (Q : Nat → Prop) (h1 : Q 1)
    (hp : ∀ v i c, ((v = 0 → False) → Q (v * i)) → P ⟨v, i, c⟩) : ∀ x, P x := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 9)

-- without `rewrite`
/-- error: solve_by_sat: no proof with at most 10 nodes exists in the class -/
#guard_msgs in
example (P : Recip → Prop) (Q : Nat → Prop) (h1 : Q 1)
    (hp : ∀ v i c, ((v = 0 → False) → Q (v * i)) → P ⟨v, i, c⟩) : ∀ x, P x := by
  set_option solve_by_sat.rewrite false in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 10)

-- without `inductionProofFields`
/-- error: solve_by_sat: no proof with at most 10 nodes exists in the class -/
#guard_msgs in
example (P : Recip → Prop) (Q : Nat → Prop) (h1 : Q 1)
    (hp : ∀ v i c, ((v = 0 → False) → Q (v * i)) → P ⟨v, i, c⟩) : ∀ x, P x := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields false in solve_by_sat [] (nodes := 10)

/-! ### A listed principle's premise with `≠`, and a rewrite with its equation -/

theorem fix_listed (Q : Nat → Prop) (B : Nat → Nat → Prop) (h0 : Q 0) (hb : ∀ m, B m m)
    (hne : ∀ m, m + 1 = 0 → False) (hs : ∀ m, B (m + 1 - 1) m → Q (m + 1)) : ∀ n, Q n := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "M9c2Fix.recip_ind" in solve_by_sat [] (nodes := 8)

/-- error: solve_by_sat: no proof with at most 7 nodes exists in the class -/
#guard_msgs in
example (Q : Nat → Prop) (B : Nat → Nat → Prop) (h0 : Q 0) (hb : ∀ m, B m m)
    (hne : ∀ m, m + 1 = 0 → False) (hs : ∀ m, B (m + 1 - 1) m → Q (m + 1)) : ∀ n, Q n := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "M9c2Fix.recip_ind" in solve_by_sat [] (nodes := 7)

-- without `rewrite`
/-- error: solve_by_sat: no proof with at most 8 nodes exists in the class -/
#guard_msgs in
example (Q : Nat → Prop) (B : Nat → Nat → Prop) (h0 : Q 0) (hb : ∀ m, B m m)
    (hne : ∀ m, m + 1 = 0 → False) (hs : ∀ m, B (m + 1 - 1) m → Q (m + 1)) : ∀ n, Q n := by
  set_option solve_by_sat.rewrite false in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "M9c2Fix.recip_ind" in solve_by_sat [] (nodes := 8)

-- without the listed principle
/-- error: solve_by_sat: no proof with at most 8 nodes exists in the class -/
#guard_msgs in
example (Q : Nat → Prop) (B : Nat → Nat → Prop) (h0 : Q 0) (hb : ∀ m, B m m)
    (hne : ∀ m, m + 1 = 0 → False) (hs : ∀ m, B (m + 1 - 1) m → Q (m + 1)) : ∀ n, Q n := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "" in solve_by_sat [] (nodes := 8)

/-! ### The proofs found -/

/--
info: theorem M9c2Fix.fix_field : ∀ (P : Recip → Prop) (Q : Nat → Prop),
  Q 1 →
    (∀ (v i : Nat) (c : v ≠ 0 → v * i = 1), ((v = 0 → False) → Q (v * i)) → P { val := v, inv := i, cancel := c }) →
      ∀ (x : Recip), P x :=
fun P Q h1 hp x =>
  Recip.casesOn x fun val inv cancel =>
    hp val inv (fun a => cancel fun a_1 => a a_1) fun a =>
      (fun a b h hp => Eq.mpr (congrArg (fun y => Q y) h) hp) (val * inv) 1 (cancel fun a_1 => a a_1) h1
-/
#guard_msgs in
#print fix_field

/--
info: theorem M9c2Fix.fix_listed : ∀ (Q : Nat → Prop) (B : Nat → Nat → Prop),
  Q 0 →
    (∀ (m : Nat), B m m) →
      (∀ (m : Nat), m + 1 = 0 → False) → (∀ (m : Nat), B (m + 1 - 1) m → Q (m + 1)) → ∀ (n : Nat), Q n :=
fun Q B h0 hb hne hs n =>
  recip_ind h0
    (fun n a =>
      hs n ((fun a b x0 h hp => Eq.mpr (congrArg (fun y => B y x0) h) hp) (n + 1 - 1) n n (a fun a => hne n a) (hb n)))
    n
-/
#guard_msgs in
#print fix_listed

/-! ### The mutation check `noPreprocess`: the internal error of the stop, and a lost proof -/

/--
error: solve_by_sat: internal: the compiled rule rw.Ne.subst.2@ground#3 is [c:False,
 c:Eq(lvl:succ(lvl:zero), c:Nat, ?a#15, ?b#16),
 c:False,
 c:Eq(lvl:succ(lvl:zero), c:Nat, ?x0#17, ?a#15)] (local to none), not the clause [c:Ne(lvl:succ(lvl:zero), c:Nat, ?rw.Ne.subst.2@ground#3.x2, ?rw.Ne.subst.2@ground#3.a),
 c:Eq(lvl:succ(lvl:zero), c:Nat, ?rw.Ne.subst.2@ground#3.a, ?rw.Ne.subst.2@ground#3.b),
 c:Ne(lvl:succ(lvl:zero), c:Nat, ?rw.Ne.subst.2@ground#3.x2, ?rw.Ne.subst.2@ground#3.b)] (local to none) of the selection (M9_PLAN 3.1)
-/
#guard_msgs in
set_option solve_by_sat.inductionUsingMutant "noPreprocess" in
example (P : Recip → Prop) (Q : Nat → Prop) (h1 : Q 1)
    (hp : ∀ v i c, ((v = 0 → False) → Q (v * i)) → P ⟨v, i, c⟩) : ∀ x, P x := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 10)

/-- error: solve_by_sat: no proof with at most 8 nodes exists in the class -/
#guard_msgs in
set_option solve_by_sat.inductionUsingMutant "noPreprocess" in
example (Q : Nat → Prop) (B : Nat → Nat → Prop) (h0 : Q 0) (hb : ∀ m, B m m)
    (hne : ∀ m, m + 1 = 0 → False) (hs : ∀ m, B (m + 1 - 1) m → Q (m + 1)) : ∀ n, Q n := by
  set_option solve_by_sat.rewrite true in set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "M9c2Fix.recip_ind" in solve_by_sat [] (nodes := 8)

/-! ### An instance binder gets no case analysis on its proof fields (6.11, decision 2), and `verbose` says why

Since M9_PLAN 6.14 (decision 3) an instance binder is never an `induction` candidate at all, so the reason is 6.14's;
the binder still gets no rule, and the proof is the same. -/

/--
info: solve_by_sat: induction: no rule on inst: it is an instance binder (its type is the class M9c2Fix.Pointed): never an induction candidate (M9_PLAN 6.14)
---
info: solve_by_sat: induction: 0 rules; no rule: inst: it is an instance binder (its type is the class M9c2Fix.Pointed): never an induction candidate (M9_PLAN 6.14)
---
info: solve_by_sat: N = 3, 1110 variables, 5191 clauses; proof with 1 nodes: fun α#0 P#1 inst#2 h => h
-/
#guard_msgs in
set_option solve_by_sat.verbose true in
example (α : Type) (P : α → Prop) (h : ∀ [Pointed α], P Pointed.pt) : ∀ [Pointed α], P Pointed.pt := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 3)

end fix

end M9c2Fix
