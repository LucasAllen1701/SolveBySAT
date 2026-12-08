/-
Milestone 10, stage 10a (M10_PLAN 2.3): feedback while the call runs.

Lean 4.36 can show a tactic's lines in the editor while it runs (NOTES.md, "10a", step 4): `solve_by_sat` is an
`incremental` tactic, resolves its own snapshot with a chain of promises, and resolves one per line. Without a snapshot
(`lake build`, `lake env lean`, or under a tactic that is not incremental) the lines go to the standard error stream.
Always, with `feedback` on, a summary when the call ends: in the "Try this" message on success (`Test/M10TryThis.lean`),
in the info message when `suggest` is off, in the error on failure.

- `snap_lines tac` (`Test/M10Util.lean`) runs `tac` with a snapshot, as the language server gives one, and reports the
  lines published in it; `#stderr_msgs` reports what was written on the standard error stream. Times are `_ s`.
- The language server itself is exercised by `eval/m10/probe/lsp_probe.py` (step 4's evidence, not run here).

Run: `lake env lean Test/M10Feedback.lean` — success means no errors.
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
pin_option solve_by_sat.timeout 30
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback true
pin_option solve_by_sat.suggest false

/-! ### Without a snapshot: the lines on the standard error stream, the summary in the messages -/

/--
info: solve_by_sat: summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, no proof
  N = 2: 93 variables, 301 clauses, _ s, no proof
  N = 3: 183 variables, 883 clauses, _ s, proof with 3 nodes
  the proof is minimal: no proof with fewer than 3 nodes exists in the class
  total _ s
---
info: stderr:
solve_by_sat: N = 1: 34 variables, 56 clauses, solving…
solve_by_sat: N = 2: 93 variables, 301 clauses, solving…
solve_by_sat: N = 3: 183 variables, 883 clauses, solving…
-/
#guard_msgs in
#stderr_msgs in
#norm_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat []

/-! ### With a snapshot (as in the editor): the lines in the snapshot, nothing on the standard error stream -/

/--
info: solve_by_sat: summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, no proof
  N = 2: 93 variables, 301 clauses, _ s, no proof
  N = 3: 183 variables, 883 clauses, _ s, proof with 3 nodes
  the proof is minimal: no proof with fewer than 3 nodes exists in the class
  total _ s
---
info: snapshot lines:
solve_by_sat: N = 1: 34 variables, 56 clauses, solving…
solve_by_sat: N = 2: 93 variables, 301 clauses, solving…
solve_by_sat: N = 3: 183 variables, 883 clauses, solving…
---
info: stderr:
-/
#guard_msgs in
#stderr_msgs in
#norm_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  snap_lines solve_by_sat []

-- on failure, the summary is in the error; the lines are in the snapshot
/--
info: snapshot lines:
solve_by_sat: N = 1: 34 variables, 56 clauses, solving…
solve_by_sat: N = 2: 93 variables, 301 clauses, solving…
---
error: solve_by_sat: no proof with at most 2 nodes exists in the class
solve_by_sat: summary (N search up to maxNodes = 2, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, no proof
  N = 2: 93 variables, 301 clauses, _ s, no proof
  total _ s
---
info: stderr:
-/
#guard_msgs in
#stderr_msgs in
#norm_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  snap_lines solve_by_sat [] (maxNodes := 2)

-- `solve_by_sat!`: a line per phase
/--
info: solve_by_sat!: the proof was found in phase 2 (with rewriteMiddle, induction and its proof fields)
solve_by_sat! phase 2 (with rewriteMiddle, induction and its proof fields): summary (N search up to maxNodes = 4, time limit 30 s):
  compiled in _ s: 2 goal positions, 4 clauses
  N = 1: 32 variables, 101 clauses, _ s, no proof
  N = 2: 76 variables, 333 clauses, _ s, no proof
  N = 3: 140 variables, 795 clauses, _ s, proof with 3 nodes
  the proof is minimal: no proof with fewer than 3 nodes exists in the class
  total _ s
---
info: snapshot lines:
solve_by_sat!: phase 1 (the call as given)
solve_by_sat: N = 1: 28 variables, 98 clauses, solving…
solve_by_sat: N = 2: 65 variables, 261 clauses, solving…
solve_by_sat: N = 3: 120 variables, 554 clauses, solving…
solve_by_sat: N = 4: 178 variables, 923 clauses, solving…
solve_by_sat!: phase 2 (with rewriteMiddle, induction and its proof fields)
solve_by_sat: N = 1: 32 variables, 101 clauses, solving…
solve_by_sat: N = 2: 76 variables, 333 clauses, solving…
solve_by_sat: N = 3: 140 variables, 795 clauses, solving…
---
info: stderr:
-/
#guard_msgs in
#stderr_msgs in
#norm_msgs in
set_option maxHeartbeats 0 in
example (P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b := by
  snap_lines solve_by_sat! [] (maxNodes := 4)

/-! ### `feedback` off: no lines, no summary -/

/--
info: snapshot lines:
---
info: stderr:
-/
#guard_msgs in
#stderr_msgs in
set_option solve_by_sat.feedback false in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  snap_lines solve_by_sat []
