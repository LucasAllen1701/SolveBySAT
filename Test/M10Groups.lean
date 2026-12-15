/-
Milestone 10, 10d-fix-2 (M10_PLAN 7.6.2): grouped options.

1. **Every value of every group gives the switches of 7.6.2's table** (`#switches`: the arguments parsed and applied to
   the options in scope, as the tactic does), and a group the call does not give leaves the switches in scope.
2. **Any order**: the six options in any order give the same options.
3. **An option given twice is an error**; the mutation `solve_by_sat.argsMutant = "repeat"` removes the check, and the
   call is then accepted.
4. **`solve_by_sat!`'s raising**: phase 2 raises `rewrite` from `true` to `middle` and `cases` from `true` to
   `induction`, and keeps any other value; when neither is raised, phase 2 is not run.
5. **The settings stay** (`set_option solve_by_sat.X`), and `classical`'s setting still turns on both of its switches
   when the call does not give the group.

The pinned call of each group is re-elaborated in `Test/M10TryThis.lean` (`#reelab`).

Run: `lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so Test/M10Groups.lean` — success means no errors.
-/
import SolveBySat
import Test.Pin
import Test.M10Util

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
pin_option solve_by_sat.timeout 30
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest false

namespace M10Groups

open Lean Elab Command SolveBySat

/-- The options a call's arguments give, from the options in scope. -/
def switchesOf (call : String) (phase2? : Bool := false) : CommandElabM String := liftTermElabM do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic call | throwError "does not parse: {call}"
  let mv ← Meta.mkFreshExprMVar (mkConst ``True)
  let r ← IO.mkRef ({} : Args)
  discard <| Tactic.run mv.mvarId! (do r.set (← parseArgs stx[1]))
  let a ← r.get
  let o := a.apply (← getOptions)
  let (o, raised) := if phase2? then phase2 o else (o, #[])
  let b (x : Bool) := if x then "1" else "0"
  let pf := if o.contains `solve_by_sat.inductionProofFields then b (solve_by_sat.inductionProofFields.get o) else "-"
  let head := if a.only || !a.H.isEmpty then s!"only {b a.only} H {a.H} " else ""
  return s!"{head}nodes {a.nodes?} maxNodes {solve_by_sat.maxNodes.get o} timeout {solve_by_sat.timeout.get o}: \
    iffEq {b (solve_by_sat.iffEq.get o)} rewrite {b (solve_by_sat.rewrite.get o)} \
    middle {b (solve_by_sat.rewriteMiddle.get o)} liberal {b (solve_by_sat.rewriteLiberal.get o)} | \
    cases {b (solve_by_sat.cases.get o)} induction {b (solve_by_sat.induction.get o)} proofFields {pf} \
    using \"{solve_by_sat.inductionUsing.get o}\" | byCases {b (solve_by_sat.byCases.get o)} \
    byContra {b (solve_by_sat.byContra.get o)}{if phase2? then s!" | raised {raised}" else ""}"

syntax "#switches " str : command
syntax "#phase2 " str : command

elab_rules : command
  | `(#switches $s:str) => do logInfo (← switchesOf s.getString)
  | `(#phase2 $s:str) => do logInfo (← switchesOf s.getString (phase2? := true))

/-! ### 1. The table -/

/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 0 -/
#guard_msgs in #switches "solve_by_sat"

/-- info: nodes none maxNodes 10 timeout 30: iffEq 0 rewrite 0 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (rewrite := false)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 0 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (rewrite := iff)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (rewrite := true)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 1 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (rewrite := middle)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 1 liberal 1 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (rewrite := liberal)"

/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 0 induction 0 proofFields 0 using "" | byCases 0 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (cases := false)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (cases := true)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 1 proofFields 1 using "" | byCases 0 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (cases := induction)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 1 proofFields 1 using "Nat.strongRecOn,Nat.mod.inductionOn" | byCases 0 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (cases := [Nat.strongRecOn, Nat.mod.inductionOn])"

/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (classical := false)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 1 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (classical := byCases)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 1 -/
#guard_msgs in #switches "solve_by_sat (classical := byContra)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 1 byContra 1 -/
#guard_msgs in #switches "solve_by_sat (classical := true)"

-- the plain options, `only` and the list
/-- info: only 1 H #[Nat.le_trans, Nat.le_refl] nodes (some 7) maxNodes 4 timeout 5: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 0 -/
#guard_msgs in #switches "solve_by_sat only [Nat.le_trans, Nat.le_refl] (nodes := 7) (maxNodes := 4) (timeout := 5)"

/-! ### 2. Any order -/

/-- info: nodes (some 3) maxNodes 4 timeout 5: iffEq 1 rewrite 0 middle 0 liberal 0 | cases 0 induction 0 proofFields 0 using "" | byCases 1 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (classical := byCases) (nodes := 3) (rewrite := iff) (cases := false) (timeout := 5) (maxNodes := 4)"
/-- info: nodes (some 3) maxNodes 4 timeout 5: iffEq 1 rewrite 0 middle 0 liberal 0 | cases 0 induction 0 proofFields 0 using "" | byCases 1 byContra 0 -/
#guard_msgs in #switches "solve_by_sat (maxNodes := 4) (timeout := 5) (cases := false) (rewrite := iff) (nodes := 3) (classical := byCases)"
/-- info: nodes (some 3) maxNodes 4 timeout 5: iffEq 1 rewrite 0 middle 0 liberal 0 | cases 0 induction 0 proofFields 0 using "" | byCases 1 byContra 0 -/
#guard_msgs in #switches "solve_by_sat! (cases := false) (timeout := 5) (classical := byCases) (maxNodes := 4) (rewrite := iff) (nodes := 3)"

/-! ### 3. An option given twice is an error -/

/-- error: solve_by_sat: the option `nodes` is given twice -/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat (nodes := 3) (nodes := 4)

/-- error: solve_by_sat: the option `rewrite` is given twice -/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat! (rewrite := true) (cases := true) (rewrite := false)

/-- error: solve_by_sat: the option `classical` is given twice -/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat (classical := false) (classical := false)

-- the mutation check: without the check, the same call is accepted (and proves its goal)
#guard_msgs in
set_option solve_by_sat.argsMutant "repeat" in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat (nodes := 3) (nodes := 4)

/-! ### 4. `solve_by_sat!`'s raising -/

/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 1 liberal 0 | cases 1 induction 1 proofFields 1 using "" | byCases 0 byContra 0 | raised #[rewrite := middle, cases := induction] -/
#guard_msgs in #phase2 "solve_by_sat!"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 1 liberal 0 | cases 1 induction 1 proofFields 1 using "" | byCases 0 byContra 0 | raised #[rewrite := middle, cases := induction] -/
#guard_msgs in #phase2 "solve_by_sat! (rewrite := true) (cases := true)"
-- any other value is kept
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 0 middle 0 liberal 0 | cases 1 induction 1 proofFields 1 using "" | byCases 0 byContra 0 | raised #[cases := induction] -/
#guard_msgs in #phase2 "solve_by_sat! (rewrite := iff)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 1 liberal 1 | cases 1 induction 1 proofFields 1 using "" | byCases 0 byContra 0 | raised #[cases := induction] -/
#guard_msgs in #phase2 "solve_by_sat! (rewrite := liberal)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 1 liberal 0 | cases 0 induction 0 proofFields 0 using "" | byCases 0 byContra 0 | raised #[rewrite := middle] -/
#guard_msgs in #phase2 "solve_by_sat! (cases := false)"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 1 liberal 0 | cases 1 induction 1 proofFields 1 using "Nat.strongRecOn" | byCases 0 byContra 0 | raised #[rewrite := middle] -/
#guard_msgs in #phase2 "solve_by_sat! (cases := [Nat.strongRecOn])"
/-- info: nodes none maxNodes 10 timeout 30: iffEq 0 rewrite 0 middle 0 liberal 0 | cases 1 induction 1 proofFields 1 using "" | byCases 0 byContra 1 | raised #[] -/
#guard_msgs in #phase2 "solve_by_sat! (rewrite := false) (cases := induction) (classical := byContra)"

-- in a call: phase 2 finds the proof, its label names what it raised
/--
info: solve_by_sat!: the proof was found in phase 2 (with rewrite := middle and cases := induction)
solve_by_sat! phase 2 (with rewrite := middle and cases := induction): summary (N search up to maxNodes = 4, time limit 30 s):
  compiled in _ s: 2 goal positions, 4 clauses
  N = 1: 32 variables, 101 clauses, _ s, no proof
  N = 2: 76 variables, 333 clauses, _ s, no proof
  N = 3: 140 variables, 795 clauses, _ s, proof with 3 nodes
  the proof is minimal: no proof with fewer than 3 nodes exists in the class
  total _ s
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.feedback true in
set_option solve_by_sat.suggest false in
example (P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b := by
  solve_by_sat! (maxNodes := 4)

/--
info: solve_by_sat!: the proof was found in phase 2 (with cases := induction)
solve_by_sat! phase 2 (with cases := induction): summary (N search up to maxNodes = 4, time limit 30 s):
  compiled in _ s: 2 goal positions, 4 clauses
  N = 1: 32 variables, 101 clauses, _ s, no proof
  N = 2: 76 variables, 333 clauses, _ s, no proof
  N = 3: 140 variables, 795 clauses, _ s, proof with 3 nodes
  the proof is minimal: no proof with fewer than 3 nodes exists in the class
  total _ s
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.feedback true in
example (P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b := by
  solve_by_sat! (maxNodes := 4) (rewrite := false)

-- neither raised: phase 2 would repeat phase 1, and is not run
/--
error: solve_by_sat!: no proof in phase 1; phase 2 was not run, because the call's `rewrite` and `cases` are not `true`, so it would repeat phase 1.
phase 1 (the call as given): solve_by_sat: no proof with at most 4 nodes exists in the class
-/
#guard_msgs in
example (P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b := by
  solve_by_sat! (maxNodes := 4) (rewrite := iff) (cases := false)

/-! ### 5. The settings stay -/

/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 1 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 0 -/
#guard_msgs in
set_option solve_by_sat.rewriteMiddle true in
#switches "solve_by_sat"

-- a group in the call sets all its switches, whatever the settings
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 0 -/
#guard_msgs in
set_option solve_by_sat.rewriteMiddle true in
#switches "solve_by_sat (rewrite := true)"

-- `classical`'s setting turns on both switches, unless the call gives the group
/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 1 byContra 1 -/
#guard_msgs in
set_option solve_by_sat.classical true in
#switches "solve_by_sat"

/-- info: nodes none maxNodes 10 timeout 30: iffEq 1 rewrite 1 middle 0 liberal 0 | cases 1 induction 0 proofFields 0 using "" | byCases 0 byContra 1 -/
#guard_msgs in
set_option solve_by_sat.classical true in
#switches "solve_by_sat (classical := byContra)"

-- the old single switches are no longer call options
/-- error: <input>:1:13: expected end of input -/
#guard_msgs in
#eval show CommandElabM Unit from do
  match Parser.runParserCategory (← getEnv) `tactic "solve_by_sat (iffEq := true)" with
  | .ok _ => logInfo "parsed"
  | .error e => throwError e

end M10Groups
