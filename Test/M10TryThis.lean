/-
Milestone 10, stage 10a (M10_PLAN 2.8): "Try this".

On success the tactic offers, through core's `TryThis`: the pinned call (`solve_by_sat` with the constants of H the
proof uses, `(nodes := k)` at the N found, and the options it needed that differ from those in scope), and the proof
term as `exact …` when its printed text, parsed again, elaborates in the state before the call (default pretty-printer
settings, then `pp.analyze`, then `pp.explicit`, each also under `expose_names`). A pinned call with fewer constants or
options than the call is run before it is offered; if it finds no proof, the call's own constants and options are
offered. `solve_by_sat.suggest` (default true) turns the suggestions off.

**The re-elaboration test** (`#reelab`): each goal is elaborated as `example <statement> := by <call>`; each suggestion
it offers is pasted as text into a fresh `example <statement> := by <suggestion>`, which must elaborate without error.
The goals: Lean tests of milestones 2 to 9, and goals of each of the four benchmarks (`eval/m9b/bench.jsonl`,
`eval/m9c/bench2.jsonl`, `eval/m9c2/bench3.jsonl`, `eval/m9b2/bench4.jsonl`), each with the options its milestone
needed, without `(nodes := N)` (the N search). `#reelab_summary` reports the counts and fails if a suggestion offered
does not close its goal, or if fewer than 30 goals were proved.

The time limit is 20 s per call and `maxHeartbeats` is 0: a goal not proved in time is reported, not failed.

Run: `lake env lean Test/M10TryThis.lean` — success means no errors.
-/
import SolveBySat
import Test.Pin
import Test.M10Util
import Test.MathBench2
import Test.MathBench3

-- The milestone 9 options at their defaults (M9_PLAN 6.14) and the milestone 10 options, each set explicitly
-- (`Test/Pin.lean`): the time limit is explicit, so that no result depends on the machine's speed.
pin_option solve_by_sat.iffEq true
pin_option solve_by_sat.rewrite true
pin_option solve_by_sat.eqTrans true
pin_option solve_by_sat.rewriteTrim true
pin_option solve_by_sat.rewriteLiberal false
pin_option solve_by_sat.rewriteMiddle false
pin_option solve_by_sat.cases true
pin_option solve_by_sat.induction false
pin_option solve_by_sat.inductionProofFields false
pin_option solve_by_sat.inductionUsing ""
pin_option solve_by_sat.byCases false
pin_option solve_by_sat.byContra false
pin_option solve_by_sat.maxNodes 10
pin_option solve_by_sat.timeout 20
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest true

set_option maxHeartbeats 0

namespace M10TryThis

open Lean Elab Command SolveBySat SolveBySat.M10

/-! ### The message -/

/--
info: Try these:
  [apply] solve_by_sat [] (nodes := 3)
  [apply] exact h₂ (h₁ p)
-/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat []

-- unused constants are left out of the pinned call (it is checked first)
/--
info: Try these:
  [apply] solve_by_sat [Eq.symm] (nodes := 2)
  [apply] exact Eq.symm h
-/
#guard_msgs in
example (a b : Nat) (h : a = b) : b = a := by
  solve_by_sat [Eq.symm, Nat.add_comm, Nat.mul_comm]

-- an option the proof needs is kept; one it does not need is left out. (10d-fix-2, the changeover: the options are now
-- set before the call, so both are in scope and the pinned call, pasted in their place, repeats neither; the filter is
-- still tested by `solve_by_sat!`'s phase 2 below, whose `rewriteMiddle` is left out)
/--
info: Try these:
  [apply] solve_by_sat [] (nodes := 3)
  [apply] exact fun b => Bool.casesOn b hf ht
-/
#guard_msgs in
example (P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b := by
  set_option solve_by_sat.induction true in set_option solve_by_sat.byContra true in solve_by_sat []

-- `solve_by_sat!`'s phase 2: the pinned call is a `solve_by_sat` with the options of phase 2 it needed
/--
info: Try these:
  [apply] solve_by_sat [] (nodes := 3) (induction := true) (inductionProofFields := true)
  [apply] exact fun b => Bool.casesOn b hf ht
solve_by_sat!: the proof was found in phase 2 (with rewriteMiddle, induction and its proof fields)
-/
#guard_msgs in
example (P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b := by
  solve_by_sat! [] (maxNodes := 4)

-- with the summary below the suggestions
/--
info: Try these:
  [apply] solve_by_sat [] (nodes := 3)
  [apply] exact h₂ (h₁ p)
solve_by_sat: summary (N search up to maxNodes = 10, time limit 20 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, no proof
  N = 2: 93 variables, 301 clauses, _ s, no proof
  N = 3: 183 variables, 883 clauses, _ s, proof with 3 nodes
  the proof is minimal: no proof with fewer than 3 nodes exists in the class
  total _ s
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.feedback true in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat []

-- `suggest` off: nothing
#guard_msgs in
set_option solve_by_sat.suggest false in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat []

/-! ### The re-elaboration test -/

/-- Elaborate a command given as text; its error messages, if any (the messages are not kept). -/
def elabText (txt : String) : CommandElabM (Array String) := do
  let stx ← match Parser.runParserCategory (← getEnv) `command txt with
    | .ok s => pure s
    | .error e => return #[s!"does not parse: {e}"]
  let before ← modifyGet fun st => (st.messages, { st with messages := {} })
  elabCommand stx
  let msgs := (← get).messages
  modify fun st => { st with messages := before }
  msgs.toList.filter (·.severity == .error) |>.toArray.mapM fun m => m.data.toString

/-- `#reelab "key" "pre" "statement" "call"`: `pre` is put before `example` (an `open … in`, or empty). -/
syntax (name := reelab) "#reelab " str str str str : command

@[command_elab reelab] def elabReelab : CommandElab := fun stx => do
  let some key := stx[1].isStrLit? | throwUnsupportedSyntax
  let some pre := stx[2].isStrLit? | throwUnsupportedSyntax
  let some stmt := stx[3].isStrLit? | throwUnsupportedSyntax
  let some call := stx[4].isStrLit? | throwUnsupportedSyntax
  tally.modify fun t => { t with goals := t.goals + 1 }
  lastSuggestions.set #[]
  lastExactInfo.set ""
  let errs ← elabText s!"{pre} example {stmt} := by\n  {call}"
  -- 10d-fix-2 (M10_PLAN 7.6.2, the changeover): a call's options may be `set_option solve_by_sat.X v in` before it; a
  -- suggestion replaces the tactic call only, so it is pasted after them, as in the editor
  let parts := call.splitOn " in solve_by_sat"
  let opts := if parts.length > 1 then " in solve_by_sat".intercalate parts.dropLast ++ " in " else ""
  let suggs ← lastSuggestions.get
  if !errs.isEmpty || suggs.isEmpty then
    logInfo s!"{key}: not proved ({(errs[0]?.getD "no suggestion").take 90})"
    return
  tally.modify fun t => { t with proved := t.proved + 1 }
  let info ← lastExactInfo.get
  let mut line := s!"{key}: "
  for h : i in [0:suggs.size] do
    let s := suggs[i]
    let e ← elabText s!"{pre} example {stmt} := by\n  {opts}{s}"
    let ok := e.isEmpty
    if i == 0 then
      line := line ++ s!"pinned `{opts}{s}` {if ok then "ok" else "FAILS"}"
      if ok then tally.modify fun t => { t with pinnedOk := t.pinnedOk + 1 }
    else
      line := line ++ s!"; exact ({info}) {if ok then "ok" else "FAILS"}"
      tally.modify fun t =>
        let settings := match t.settings.findIdx? (·.1 == info) with
          | some j => t.settings.modify j fun (n, c) => (n, c + 1)
          | none => t.settings.push (info, 1)
        { t with exactOffered := t.exactOffered + 1, exactOk := t.exactOk + (if ok then 1 else 0), settings }
    unless ok do tally.modify fun t => { t with failures := t.failures.push s!"{key}: `{s}`: {e[0]!}" }
  if suggs.size == 1 then
    line := line ++ s!"; exact {info}"
    tally.modify fun t => { t with leftOut := t.leftOut.push s!"{key}: {info}" }
  logInfo line

/-- `#reelab_summary`: the counts; an error if a suggestion offered does not close its goal or fewer than 30 goals
were proved. -/
syntax (name := reelabSummary) "#reelab_summary" : command

@[command_elab reelabSummary] def elabReelabSummary : CommandElab := fun _ => do
  let t ← tally.get
  logInfo m!"goals {t.goals}, proved {t.proved}; pinned calls that close their goal: {t.pinnedOk} of {t.proved}; \
    exact terms offered {t.exactOffered}, of which close their goal: {t.exactOk}; left out: {t.leftOut.size}\n\
    pretty-printer settings of the exact terms offered: \
    {", ".intercalate (t.settings.toList.map fun (n, c) => s!"{n} {c}")}\n\
    left out:{String.join (t.leftOut.toList.map ("\n  " ++ ·))}"
  unless t.failures.isEmpty do
    throwError "suggestions that do not close their goal:\n{"\n".intercalate t.failures.toList}"
  unless t.proved ≥ 30 do throwError "only {t.proved} goals proved (at least 30 needed)"

/-- info: M2 le_trans: pinned `solve_by_sat [Nat.le_trans] (nodes := 5)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M2 le_trans" "" "(x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w" "solve_by_sat [Nat.le_trans]"

/-- info: M2 imp_chain: pinned `solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M2 imp_chain" "" "(A B C : Prop) : (A → B) → (B → C) → A → C" "solve_by_sat []"

/-- info: M2 forall_inst: pinned `solve_by_sat [] (nodes := 2)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M2 forall_inst" "" "(P Q : Nat → Prop) (a : Nat) (h : ∀ y, P y → Q y) (hp : P a) : Q a" "solve_by_sat []"

/-- info: M2 le_refl: pinned `solve_by_sat [Nat.le_refl] (nodes := 1)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M2 le_refl" "" "(n : Nat) : n ≤ n" "solve_by_sat [Nat.le_refl]"

/-- info: M2 unused_var: pinned `solve_by_sat [] (nodes := 2)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M2 unused_var" "" "(Q : Nat → Prop) (P0 : Prop) (k : Nat) (h : ∀ y, Q y → P0) (q : ∀ z, Q z) : P0" "solve_by_sat []"

/-- info: M3 and_intro: pinned `solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M3 and_intro" "" "(A B : Prop) (ha : A) (hb : B) : A ∧ B" "solve_by_sat []"

/-- info: M3 or_inr: pinned `solve_by_sat [] (nodes := 2)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M3 or_inr" "" "(A B : Prop) (hb : B) : A ∨ B" "solve_by_sat []"

/-- info: M3 exists_intro: pinned `solve_by_sat [] (nodes := 2)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M3 exists_intro" "" "(a b : Nat) (h : a ≤ b) : ∃ x, x ≤ b" "solve_by_sat []"

/-- info: M3 and_right: pinned `solve_by_sat [] (nodes := 1)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M3 and_right" "" "(A B : Prop) (h : A ∧ B) : B" "solve_by_sat []"

/-- info: M3 imp_and: pinned `solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M3 imp_and" "" "(A : Prop) (a : A) : (A → A) ∧ A" "solve_by_sat []"

/-- info: M5 D1: pinned `solve_by_sat [Nat.le_refl, Nat.zero] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M5 D1" "" ": ∃ n : Nat, n ≤ n" "solve_by_sat [Nat.le_refl, Nat.zero]"

/-- info: M5 D3: pinned `solve_by_sat [Nat.zero] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M5 D3" "" "(Q : Nat → Prop) (q : ∀ m, Q (Nat.succ m)) : ∃ n, Q n" "solve_by_sat [Nat.zero]"

/-- info: M5 D4: pinned `solve_by_sat [Int.ofNat, Nat.zero] (nodes := 4)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M5 D4" "" ": ∃ i : Int, True" "solve_by_sat [Int.ofNat, Nat.zero]"

/-- info: M5 D7: pinned `solve_by_sat [Eq.refl] (nodes := 2)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M5 D7" "" ": ∃ n : Nat, n = 1" "solve_by_sat [Eq.refl]"

/-- info: M7 R3b: pinned `solve_by_sat [Eq.refl] (nodes := 1)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M7 R3b" "" "{α : Type u} {β : Type v} (x : List (α × β)) : x = x" "solve_by_sat [Eq.refl]"

/-- info: M9 not_le: pinned `solve_by_sat [Nat.not_le] (nodes := 1)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M9 not_le" "" "(a b : Nat) : (¬ a ≤ b) = (b < a)" "solve_by_sat [Nat.not_le]"

/-- info: M9 local_iff: pinned `solve_by_sat [] (nodes := 1)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M9 local_iff" "" "(A B : Prop) (h : A ↔ B) : B = A" "solve_by_sat []"

/-- info: M9 nested_iff: pinned `solve_by_sat [] (nodes := 1)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M9 nested_iff" "" "(A B C : Prop) (h : C ∧ (A ↔ B)) : A = B" "solve_by_sat []"

/-- info: M9 forall_iff: pinned `solve_by_sat [] (nodes := 1)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M9 forall_iff" "" "(P Q : Nat → Prop) (h : ∀ x : Nat, P x ↔ Q x) : P 0 = Q 0" "solve_by_sat []"

/-- info: M9 rewrite_add_zero: pinned `solve_by_sat [Nat.add_zero] (nodes := 2)` ok; exact (beta, default) ok -/
#guard_msgs in
#reelab "M9 rewrite_add_zero" "" "(a : Nat) : Nat.succ (a + 0) = Nat.succ a" "solve_by_sat [Nat.add_zero]"

/-- info: M9 rewrite_trans: pinned `solve_by_sat [] (nodes := 4)` ok; exact (beta, default) ok -/
#guard_msgs in
#reelab "M9 rewrite_trans" "" "(f : Nat → Int) (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : f a = f c" "solve_by_sat []"

/-- info: M9 rewrite_subst: pinned `solve_by_sat [] (nodes := 3)` ok; exact (beta, default) ok -/
#guard_msgs in
#reelab "M9 rewrite_subst" "" "(P : Nat → Prop) (a b : Nat) (h : a = b) (hp : P b) : P a" "solve_by_sat []"

/-- info: M9c nat_ind: pinned `set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 4)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M9c nat_ind" "" "(P : Nat → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n" "set_option solve_by_sat.induction true in solve_by_sat []"

/-- info: M9c list_ind: pinned `set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 4)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M9c list_ind" "" "(P : List Nat → Prop) (h0 : P []) (hs : ∀ a l, P l → P (a :: l)) : ∀ l, P l" "set_option solve_by_sat.induction true in solve_by_sat []"

/-- info: M9c2 fin_mk: pinned `set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M9c2 fin_mk" "" "(n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i" "set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat []"

/-- info: M9c2 subtype_mk: pinned `set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M9c2 subtype_mk" "" "(p : Nat → Prop) (Q : Subtype p → Prop) (hq : ∀ (x : Nat) (h : p x), Q ⟨x, h⟩) : ∀ s, Q s" "set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat []"

/-- info: M9b2 dne: pinned `set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 4)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M9b2 dne" "" "(A : Prop) : ¬¬A → A" "set_option solve_by_sat.byContra true in solve_by_sat []"

/-- info: M9b2 contrapos: pinned `set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 5)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M9b2 contrapos" "" "(A B : Prop) : (¬B → ¬A) → A → B" "set_option solve_by_sat.byContra true in solve_by_sat []"

/-- info: M9b2 order: pinned `set_option solve_by_sat.byContra true in solve_by_sat [Nat.lt_of_not_le] (nodes := 5)` ok; exact (default) ok -/
#guard_msgs in
#reelab "M9b2 order" "" "(a b : Nat) (h : ¬ b < a) : a ≤ b" "set_option solve_by_sat.byContra true in solve_by_sat [Nat.lt_of_not_le]"

/-- info: bench logic_or_comm: pinned `solve_by_sat [] (nodes := 5)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench logic_or_comm" "" "(p q : Prop) : p ∨ q → q ∨ p" "solve_by_sat []"

/-- info: bench logic_disj_syllogism: pinned `solve_by_sat [] (nodes := 5)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench logic_disj_syllogism" "" "(p q : Prop) : p ∨ q → ¬p → q" "solve_by_sat []"

/-- info: bench logic_ex_falso: pinned `solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench logic_ex_falso" "" "(p q : Prop) : p → ¬p → q" "solve_by_sat []"

/-- info: bench logic_contrapositive: pinned `solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench logic_contrapositive" "" "(p q : Prop) : (p → q) → ¬q → ¬p" "solve_by_sat []"

/-- info: bench order_le_or_lt: pinned `solve_by_sat [Nat.lt_or_ge] (nodes := 5)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench order_le_or_lt" "" "(a b : Nat) : a ≤ b ∨ b < a" "solve_by_sat [Nat.lt_or_ge]"

/-- info: bench order_le_of_eq_of_le: pinned `solve_by_sat [] (nodes := 3)` ok; exact (beta, default) ok -/
#guard_msgs in
#reelab "bench order_le_of_eq_of_le" "" "(a b c : Nat) : a = b → b ≤ c → a ≤ c" "solve_by_sat []"

/-- info: bench set_subset_trans: pinned `solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench set_subset_trans" "" "{α : Type} (A B C : α → Prop) : (∀ x, A x → B x) → (∀ x, B x → C x) → ∀ x, A x → C x" "solve_by_sat []"

/-- info: bench set_nonempty_mono: pinned `solve_by_sat [] (nodes := 4)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench set_nonempty_mono" "" "{α : Type} (A B : α → Prop) : (∀ x, A x → B x) → (∃ x, A x) → ∃ x, B x" "solve_by_sat []"

/-- info: bench2 cases_bool: pinned `set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench2 cases_bool" "" "(P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b" "set_option solve_by_sat.induction true in solve_by_sat []"

/-- info: bench2 cases_option: pinned `set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench2 cases_option" "" "{α : Type} (P : Option α → Prop) (h0 : P none) (h1 : ∀ a, P (some a)) : ∀ o : Option α, P o" "set_option solve_by_sat.induction true in solve_by_sat []"

/-- info: bench2 gen_shift: pinned `set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 4)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench2 gen_shift" "" "(P : Nat → Nat → Prop) (h0 : ∀ m, P 0 m) (hs : ∀ k m, P k (m + 1) → P (k + 1) m) : ∀ n m, P n m" "set_option solve_by_sat.induction true in solve_by_sat []"

/-- info: bench2 list_ind: pinned `set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 4)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench2 list_ind" "" "{α : Type} (P : List α → Prop) (h0 : P []) (hs : ∀ a l, P l → P (a :: l)) : ∀ l, P l" "set_option solve_by_sat.induction true in solve_by_sat []"

/-- info: bench2 mynat_ind: pinned `set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 4)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench2 mynat_ind" "open MathBench2 in" "(P : MyNat → Prop) (hz : P .z) (hs : ∀ n, P n → P (.s n)) : ∀ n, P n" "set_option solve_by_sat.induction true in solve_by_sat []"

/-- info: bench2 pt_cases: pinned `set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 2)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench2 pt_cases" "open MathBench2 in" "(P : Pt → Prop) (h : ∀ a b, P ⟨a, b⟩) : ∀ p, P p" "set_option solve_by_sat.induction true in solve_by_sat []"

/-- info: bench3 strong_basic: pinned `set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "Nat.strongRecOn" in solve_by_sat [] (nodes := 4)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench3 strong_basic" "" "(P : Nat → Prop) (hs : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n" "set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing \"Nat.strongRecOn\" in solve_by_sat []"

/-- info: bench3 bag_of_list: pinned `set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing "MathBench3.Bag.inductionOn" in solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench3 bag_of_list" "open MathBench3 in" "(P Q : Bag → Prop) (hq : ∀ l, Q (Bag.ofList l)) (h : ∀ l, Q (Bag.ofList l) → P (Bag.ofList l)) : ∀ b, P b" "set_option solve_by_sat.induction true in set_option solve_by_sat.inductionUsing \"MathBench3.Bag.inductionOn\" in solve_by_sat []"

/-- info: bench3 fin_mk: pinned `set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench3 fin_mk" "" "(n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i" "set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat []"

/-- info: bench3 subtype_mk: pinned `set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench3 subtype_mk" "" "(p : Nat → Prop) (Q : Subtype p → Prop) (hq : ∀ (x : Nat) (h : p x), Q ⟨x, h⟩) : ∀ s, Q s" "set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat []"

/-- info: bench3 vector_size: pinned `set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat [] (nodes := 3)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench3 vector_size" "" "(α : Type) (n : Nat) (P : Nat → Prop) (hp : ∀ (a : Array α) (m : Nat), a.size = m → P m) : ∀ _ : Vector α n, P n" "set_option solve_by_sat.induction true in set_option solve_by_sat.inductionProofFields true in solve_by_sat []"

/-- info: bench4 contra_dne: pinned `set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 4)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench4 contra_dne" "" "(A : Prop) (h : ¬¬A) : A" "set_option solve_by_sat.byContra true in solve_by_sat []"

/-- info: bench4 contra_contrapos: pinned `set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 5)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench4 contra_contrapos" "" "(A B : Prop) (h : ¬B → ¬A) (ha : A) : B" "set_option solve_by_sat.byContra true in solve_by_sat []"

/-- info: bench4 contra_le_of_not_lt: pinned `set_option solve_by_sat.byContra true in solve_by_sat [Nat.lt_of_not_le] (nodes := 5)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench4 contra_le_of_not_lt" "" "(a b : Nat) (h : ¬b < a) : a ≤ b" "set_option solve_by_sat.byContra true in solve_by_sat [Nat.lt_of_not_le]"

/-- info: bench4 contra_irrefl: pinned `set_option solve_by_sat.byContra true in solve_by_sat [Nat.lt_irrefl] (nodes := 5)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench4 contra_irrefl" "" "(a : Nat) (P : Prop) (h : ¬P → a < a) : P" "set_option solve_by_sat.byContra true in solve_by_sat [Nat.lt_irrefl]"

/-- info: bench4 split_basic: pinned `set_option solve_by_sat.byCases true in solve_by_sat [] (nodes := 6)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench4 split_basic" "" "(A B : Prop) (h1 : A → B) (h2 : ¬A → B) : B" "set_option solve_by_sat.byCases true in solve_by_sat []"

/-- info: bench4 split_em: pinned `set_option solve_by_sat.byCases true in solve_by_sat [] (nodes := 1)` ok; exact (default) ok -/
#guard_msgs in
#reelab "bench4 split_em" "" "(A : Prop) : A ∨ ¬A" "set_option solve_by_sat.byCases true in solve_by_sat []"

/--
info: goals 54, proved 54; pinned calls that close their goal: 54 of 54; exact terms offered 54, of which close their goal: 54; left out: 0
pretty-printer settings of the exact terms offered: default 50, beta, default 4
left out:
-/
#guard_msgs in
#reelab_summary

/-! ### 10d-fix (M10_PLAN 7.5, decision 2): inaccessible hypotheses, and terms printed beta-reduced

The `exact` term is printed with the inaccessible names exposed (the names `expose_names` gives them) and offered as
`(expose_names; exact …)` when it needs them; it is printed beta-reduced, falling back to the term as it is. Each goal
below is elaborated with its call in a context (`CALL` in the text), and each suggestion offered is pasted in place of
the call and elaborated again. -/

inductive myNat where
| zero : myNat
| succ : myNat → myNat

local notation "ℕ" => myNat

open myNat in
def myAdd : ℕ → ℕ → ℕ
| zero,   y => y
| succ x, y => succ (myAdd x y)

open myNat in
theorem myZeroAdd (x : ℕ) : myAdd zero x = x := rfl
open myNat in
theorem mySuccAdd (x y : ℕ) : myAdd (succ x) y = succ (myAdd x y) := rfl

/-- `#reelab_ctx "key" "text with CALL" "call"`: the text with the call, then with each suggestion in its place. -/
syntax (name := reelabCtx) "#reelab_ctx " str str str : command

@[command_elab reelabCtx] def elabReelabCtx : CommandElab := fun stx => do
  let some key := stx[1].isStrLit? | throwUnsupportedSyntax
  let some txt := stx[2].isStrLit? | throwUnsupportedSyntax
  let some call := stx[3].isStrLit? | throwUnsupportedSyntax
  lastSuggestions.set #[]
  lastExactInfo.set ""
  -- (each text is elaborated in the environment before it: the theorem is declared again)
  let env ← getEnv
  let errs ← elabText (txt.replace "CALL" call)
  setEnv env
  let suggs ← lastSuggestions.get
  if !errs.isEmpty || suggs.isEmpty then
    throwError "{key}: not proved ({(errs[0]?.getD "no suggestion")})"
  let info ← lastExactInfo.get
  let mut lines := #[s!"{key}: exact {info}"]
  for s in suggs do
    let e ← elabText (txt.replace "CALL" s)
    setEnv env
    lines := lines.push s!"  `{s}` {if e.isEmpty then "ok" else s!"FAILS: {e[0]!}"}"
  logInfo ("\n".intercalate lines.toList)

-- the owner's goal as written (TESTING.md, finding 1): the induction hypothesis has no name (`Elab.async` off, so that
-- the theorem is elaborated before its suggestions are read)
/--
info: owner myAddZero': exact beta, default, expose_names
  `solve_by_sat [M10TryThis.mySuccAdd] (nodes := 4)` ok
  `(expose_names; exact Eq.trans (mySuccAdd n zero) (congrArg (fun y => y.succ) a_ih))` ok
-/
#guard_msgs in
#reelab_ctx "owner myAddZero'" "set_option Elab.async false in
open myNat in
theorem myAddZero' (x : ℕ) : myAdd x zero = x := by
  induction x with
  | zero   => exact myZeroAdd zero
  | succ n => CALL" "solve_by_sat [mySuccAdd] (nodes := 4)"

-- an inaccessible hypothesis from `intro`
/--
info: intro: exact default, expose_names
  `solve_by_sat [] (nodes := 2)` ok
  `(expose_names; exact h h_1)` ok
-/
#guard_msgs in
#reelab_ctx "intro" "example (P Q : Prop) : P → (P → Q) → Q := by
  intro
  intro h
  CALL" "solve_by_sat []"

-- inaccessible hypotheses from `cases`
/--
info: cases: exact default, expose_names
  `solve_by_sat [] (nodes := 2)` ok
  `(expose_names; exact hq right)` ok
-/
#guard_msgs in
#reelab_ctx "cases" "example (P Q R : Prop) (h : P ∧ Q) (hq : Q → R) : R := by
  cases h
  CALL" "solve_by_sat []"

-- decision 2.3: when the `exact` term is left out, the summary says so, and why (here the user's `pp.proofs false`
-- prints the proof argument `h₁ p` as `⋯`, which does not elaborate)
/--
info: Try this:
  [apply] solve_by_sat [] (nodes := 3)
solve_by_sat: summary (N search up to maxNodes = 10, time limit 20 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, no proof
  N = 2: 93 variables, 301 clauses, _ s, no proof
  N = 3: 183 variables, 883 clauses, _ s, proof with 3 nodes
  the proof is minimal: no proof with fewer than 3 nodes exists in the class
  total _ s
  exact term left out: its printed text did not elaborate again (default: does not elaborate)
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.feedback true in
set_option pp.proofs false in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat []

end M10TryThis
