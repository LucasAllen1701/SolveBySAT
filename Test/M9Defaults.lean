/-
The close of milestone 9 (M9_PLAN 6.14), the defaults stage: the tactic's defaults.

- The defaults of decision 2 (`#guard`s on `CompileOptions {}` and the tactic's options).
- One goal through each option that is now on by default (`iffEq`, `rewrite`, `cases`), proved by a plain
  `solve_by_sat [] (nodes := N)` at its least N (the bounds model check on; no proof at N − 1), and no proof at the
  same N with its option set off in the call.
- `inductionProofFields` follows `induction` (a `Fin` goal that needs the proof field `isLt`: proved with
  `(induction := true)` alone, not with `(inductionProofFields := false)` against it, nor without `induction`).
- Decision 3: an `[Inhabited α]` binder gets no `induction` rule, with the reason that `verbose` prints.
- The defaults are constructive: the axioms of the proofs found by them (`Lean.collectAxioms`) are `propext` at most,
  never `Classical.choice`.

This file is not pinned (`Test/Pin.lean`) for the milestone 9 options: it tests their defaults themselves. It is not in
the Lean suites' file lists. Since milestone 10 it pins the new options of milestone 10 (no time limit, no feedback, no
suggestions), which are not milestone 9's defaults.

Run: `lake env lean Test/M9Defaults.lean` — success means no errors.
-/
import SolveBySat
import Test.Pin

-- The milestone 10 options (M10_PLAN 2; `Test/Pin.lean`): no time limit, no feedback and no suggestions, as the file
-- was written.
pin_option solve_by_sat.maxNodes 10
pin_option solve_by_sat.timeout 0
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest false

open Lean Meta Elab Command

namespace M9Defaults

/-! ### The defaults (M9_PLAN 6.14, decision 2) -/

#guard (SolveBySat.CompileOptions.iffEq {})
#guard (SolveBySat.CompileOptions.rewrite {})
#guard (SolveBySat.CompileOptions.eqTrans {})
#guard (SolveBySat.CompileOptions.rewriteTrim {})
#guard (SolveBySat.CompileOptions.cases {})
#guard !(SolveBySat.CompileOptions.rewriteLiberal {})
#guard !(SolveBySat.CompileOptions.rewriteMiddle {})
#guard !(SolveBySat.CompileOptions.induction {})
#guard (SolveBySat.CompileOptions.inductionUsing {}).isEmpty
#guard (SolveBySat.CompileOptions.inductionProofFields {}).isNone
#guard !(SolveBySat.CompileOptions.byCases {})
#guard !(SolveBySat.CompileOptions.byContra {})
-- `inductionProofFields` follows `induction` unless set
#guard !(SolveBySat.CompileOptions.proofFields {})
#guard (SolveBySat.CompileOptions.proofFields { induction := true })
#guard !(SolveBySat.CompileOptions.proofFields { induction := true, inductionProofFields := some false })
#guard (SolveBySat.CompileOptions.proofFields { induction := false, inductionProofFields := some true })

-- the tactic's options read the same defaults (an unset option)
#eval show CommandElabM Unit from do
  let c := SolveBySat.compileOptionsOf {}
  unless c.iffEq && c.rewrite && c.cases && c.eqTrans && c.rewriteTrim && !c.rewriteLiberal && !c.rewriteMiddle &&
      !c.induction && c.inductionUsing.isEmpty && c.inductionProofFields.isNone && !c.byCases && !c.byContra do
    throwError "the tactic's defaults are not M9_PLAN 6.14's"
  -- set explicitly, `inductionProofFields` is its value
  let o : Options := ({} : Options).setBool `solve_by_sat.inductionProofFields false
  unless (SolveBySat.compileOptionsOf o).inductionProofFields == some false do
    throwError "solve_by_sat.inductionProofFields set to false is not `some false`"

set_option solve_by_sat.checkBounds true

/-! ### A goal through each default option, at its least N -/

-- `iffEq`: `A = B` from `A ↔ B` is the path `L = R` of the hypothesis (one node, `propext`)
theorem d_iffEq (A B : Prop) (h : A ↔ B) : A = B := by
  solve_by_sat [] (nodes := 1)

/-- error: solve_by_sat: no proof with at most 0 nodes exists in the class -/
#guard_msgs in
example (A B : Prop) (h : A ↔ B) : A = B := by
  solve_by_sat [] (nodes := 0)

/-- error: solve_by_sat: no proof with at most 1 nodes exists in the class -/
#guard_msgs in
example (A B : Prop) (h : A ↔ B) : A = B := by
  set_option solve_by_sat.iffEq false in solve_by_sat [] (nodes := 1)

-- `rewrite`: `P b` from `P a` and `a = b`, by a substitution rule
theorem d_rewrite (a b : Nat) (P : Nat → Prop) (h : a = b) (hp : P a) : P b := by
  solve_by_sat [] (nodes := 4)

/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (P : Nat → Prop) (h : a = b) (hp : P a) : P b := by
  solve_by_sat [] (nodes := 3)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (a b : Nat) (P : Nat → Prop) (h : a = b) (hp : P a) : P b := by
  set_option solve_by_sat.rewrite false in solve_by_sat [] (nodes := 4)

-- `cases`: `C` from `A ∨ B`, `A → C` and `B → C`, by `Or.elim`
theorem d_cases (A B C : Prop) (h : A ∨ B) (f : A → C) (g : B → C) : C := by
  solve_by_sat [] (nodes := 5)

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (A B C : Prop) (h : A ∨ B) (f : A → C) (g : B → C) : C := by
  solve_by_sat [] (nodes := 4)

/-- error: solve_by_sat: no proof with at most 5 nodes exists in the class -/
#guard_msgs in
example (A B C : Prop) (h : A ∨ B) (f : A → C) (g : B → C) : C := by
  set_option solve_by_sat.cases false in solve_by_sat [] (nodes := 5)

/-! ### `inductionProofFields` follows `induction` -/

-- 9c-2's `Fin` goal: the case hypothesis `isLt` proves `hq`'s premise; `(induction := true)` alone is enough
theorem d_fin (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 3)

/-- error: solve_by_sat: no proof with at most 2 nodes exists in the class -/
#guard_msgs in
example (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 2)

-- set false explicitly, against `induction`
/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
example (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields false in solve_by_sat [] (nodes := 3)

-- and with `set_option`
/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
set_option solve_by_sat.inductionProofFields false in
example (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 3)

-- without `induction`, no rule at all
/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
example (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i := by
  solve_by_sat [] (nodes := 3)

/-! ### Decision 3: an instance binder is never an `induction` candidate -/

-- `Inhabited α` is a structure with one data field (`default`), which 9c's candidate test accepted; now the binder
-- gets no rule, and the reason is a note (what `verbose` prints)
open SolveBySat in
/-- info: inst: it is an instance binder (its type is the class Inhabited): never an induction candidate (M9_PLAN 6.14) -/
#guard_msgs in
#eval show TermElabM Unit from do
  let ty ← instantiateMVars (← Term.elabTerm
    (← `(∀ {α : Type} [Inhabited α] (P : α → Prop) (_ : ∀ x, P x), P default)) none)
  let C ← compile ty #[] { induction := true }
  let some (_, why) := C.inductLeftOut.find? (·.1 == "inst") | throwError "the instance binder has no reason"
  unless C.forest.clauses.all (·.induct.isNone) do throwError "an induction rule was made"
  let mut seen := false
  for n in C.notes do
    if (← n.toString) == s!"solve_by_sat: induction: no rule on inst: {why}" then seen := true
  unless seen do throwError "no note for the instance binder"
  logInfo m!"inst: {why}"

-- through the tactic, with `verbose` (its whole output): the note, the summary, and the proof (by `h`)
/--
info: solve_by_sat: induction: no rule on inst: it is an instance binder (its type is the class Inhabited): never an induction candidate (M9_PLAN 6.14)
---
info: solve_by_sat: cases: elimination clauses False.elim 1; 0 case positions
---
info: solve_by_sat: induction: 0 rules; no rule: inst: it is an instance binder (its type is the class Inhabited): never an induction candidate (M9_PLAN 6.14)
---
info: solve_by_sat: N = 2, 357 variables, 1552 clauses; proof with 1 nodes: fun α#0 inst#1 P#2 h => h
-/
#guard_msgs in
set_option solve_by_sat.verbose true in
example {α : Type} [Inhabited α] (P : α → Prop) (h : ∀ x, P x) : P default := by
  set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 2)

/-! ### The defaults are constructive -/

open Lean in
run_cmd Elab.Command.liftCoreM do
  for n in #[``d_iffEq, ``d_rewrite, ``d_cases, ``d_fin] do
    let ax ← collectAxioms n
    if ax.contains ``Classical.choice then throwError "{n} depends on Classical.choice: {ax}"
    unless ax.all (· == ``propext) do throwError "{n} depends on an axiom other than propext: {ax}"

/-- info: 'M9Defaults.d_iffEq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms d_iffEq

end M9Defaults
