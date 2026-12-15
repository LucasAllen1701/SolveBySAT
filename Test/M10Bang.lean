/-
Milestone 10, stage 10a (M10_PLAN 2.6): `solve_by_sat!`.

Same arguments as `solve_by_sat`; two phases: the call as given (defaults, N search), then, if that finds no proof, the
same call with `rewriteMiddle`, `induction` and its proof fields on, unless the call sets them. Options given in the
call apply to both phases. Each phase has the full time limit (`Test/M10Timeout.lean`). The messages name the phase
that found the proof, or why each phase failed. Classical moves are not included (`Test/M10Classical.lean`).

`maxHeartbeats` is 0 here: under Lean's default limit, the encoder's heartbeats stop the search near N = 7 on these
goals (NOTES.md, "10a"). The time limit is 60 s, far above what the goals take.

Run: `lake env lean Test/M10Bang.lean` — success means no errors.
-/
import SolveBySat
import Test.Pin
import Test.M10Util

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
pin_option solve_by_sat.timeout 60
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest false

set_option maxHeartbeats 0

/-! ### Phase 1 proves the goal -/

/-- info: solve_by_sat!: the proof was found in phase 1 (the call as given) -/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat! []

/-! ### Phase 1 finds no proof (no induction); phase 2 does -/

/-- info: solve_by_sat!: the proof was found in phase 2 (with rewrite := middle and cases := induction) -/
#guard_msgs in
example (P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b := by
  solve_by_sat! [] (maxNodes := 4)

/-- info: solve_by_sat!: the proof was found in phase 2 (with rewrite := middle and cases := induction) -/
#guard_msgs in
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n := by
  solve_by_sat! [] (maxNodes := 4)

-- with the summary, which names the phase
/--
info: solve_by_sat!: the proof was found in phase 2 (with rewrite := middle and cases := induction)
solve_by_sat! phase 2 (with rewrite := middle and cases := induction): summary (N search up to maxNodes = 4, time limit 60 s):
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
  solve_by_sat! [] (maxNodes := 4)

/-! ### Options in the call apply to both phases: with `(cases := false)`, phase 2 keeps it and cannot prove it
(10d-fix-2, M10_PLAN 7.6.2: phase 2 raises only a group given as `true` or not given) -/

/--
error: solve_by_sat!: no proof in either phase.
phase 1 (the call as given): solve_by_sat: no proof with at most 4 nodes exists in the class
phase 2 (with rewrite := middle): solve_by_sat: no proof with at most 4 nodes exists in the class
-/
#guard_msgs in
example (P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b := by
  solve_by_sat! [] (maxNodes := 4) (cases := false)

/-! ### Neither phase: each one's reason -/

/--
error: solve_by_sat!: no proof in either phase.
phase 1 (the call as given): solve_by_sat: no proof with at most 3 nodes exists in the class
phase 2 (with rewrite := middle and cases := induction): solve_by_sat: no proof with at most 3 nodes exists in the class
-/
#guard_msgs in
example (P Q : Prop) (h : P → Q) : Q := by
  solve_by_sat! [] (maxNodes := 3)

/-! ### `(nodes := N)` applies to both phases -/

/--
error: solve_by_sat!: no proof in either phase.
phase 1 (the call as given): solve_by_sat: no proof with at most 2 nodes exists in the class
phase 2 (with rewrite := middle and cases := induction): solve_by_sat: no proof with at most 2 nodes exists in the class
-/
#guard_msgs in
example (P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b := by
  solve_by_sat! [] (nodes := 2)

/-! ### `solve_by_sat` alone (no `!`) does not do phase 2 -/

/-- error: solve_by_sat: no proof with at most 4 nodes exists in the class -/
#guard_msgs in
example (P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b := by
  solve_by_sat [] (maxNodes := 4)
