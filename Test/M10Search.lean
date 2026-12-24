/-
Milestone 10, stage 10a (M10_PLAN 2.1): N search.

Without `(nodes := N)`, the tactic compiles once, then encodes and solves at N = s(root) (R1's lower bound), s(root) + 1,
…, up to `maxNodes` (default 10); the first satisfiable N gives the proof, minimal when every smaller N was answered
UNSAT or excluded by the bounds. An early exit with s(root) = ∞ ends the search at once. With `(nodes := N)`, one CNF
for "at most N nodes", not minimised.

The summary (M10_PLAN 2.3, `feedback` on) shows each N tried; its times are replaced by `_ s` (`#norm_msgs`,
`Test/M10Util.lean`). The time limit is 30 s for every call, far above what these goals take, so that no result depends
on the machine's speed. Lines on the standard error stream (the feedback of 2.3 without a snapshot) are not checked here
(`Test/M10Feedback.lean` does).

Run: `lake env lean Test/M10Search.lean` — success means no errors.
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

/-! ### The search finds the least N (3), each smaller N answered UNSAT -/

/--
info: solve_by_sat: summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, no proof
  N = 2: 93 variables, 301 clauses, _ s, no proof
  N = 3: 183 variables, 883 clauses, _ s, proof with 3 nodes
  the proof is minimal: no proof with fewer than 3 nodes exists in the class
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat []

/-! ### `(nodes := N)`: one CNF, unchanged meaning, not minimised -/

/--
info: solve_by_sat: summary (N = 4 given, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 4: 278 variables, 1.6k clauses, _ s, proof with 3 nodes
  N = 4 was given: the proof is not minimised
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat [] (nodes := 4)

/--
error: solve_by_sat: no proof with at most 2 nodes exists in the class
solve_by_sat: summary (N = 2 given, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 2: 93 variables, 301 clauses, _ s, no proof
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat [] (nodes := 2)

-- N = 0: the message of milestone 9, before any encoding
/-- error: solve_by_sat: no proof with at most 0 nodes exists in the class -/
#guard_msgs in
#norm_msgs in
example (P : Prop) (h : P) : P := by
  solve_by_sat [] (nodes := 0)

/-! ### `maxNodes`: every N answered UNSAT gives "no proof with at most k nodes exists in the class" -/

/--
error: solve_by_sat: no proof with at most 2 nodes exists in the class
solve_by_sat: summary (N search up to maxNodes = 2, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, no proof
  N = 2: 93 variables, 301 clauses, _ s, no proof
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat [] (maxNodes := 2)

-- the option, in place of the call argument
/--
error: solve_by_sat: no proof with at most 2 nodes exists in the class
solve_by_sat: summary (N search up to maxNodes = 2, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 1: 34 variables, 56 clauses, _ s, no proof
  N = 2: 93 variables, 301 clauses, _ s, no proof
  total _ s
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.maxNodes 2 in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat []

/-! ### The search starts at s(root): here 5 (And.intro twice and three hypotheses) -/

/--
info: solve_by_sat: summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 6 goal positions, 6 clauses
  N < 5: no proof (node bounds: every proof has at least 5 nodes)
  N = 5: 661 variables, 4.2k clauses, _ s, proof with 5 nodes
  the proof is minimal: no proof with fewer than 5 nodes exists in the class
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : P ∧ Q ∧ R := by
  solve_by_sat []

-- s(root) > maxNodes: no N is tried
/--
error: solve_by_sat: no proof with at most 4 nodes exists in the class
solve_by_sat: summary (N search up to maxNodes = 4, time limit 30 s):
  compiled in _ s: 6 goal positions, 6 clauses
  N < 5: no proof (node bounds: every proof has at least 5 nodes)
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : P ∧ Q ∧ R := by
  solve_by_sat [] (maxNodes := 4)

-- without R1 (refinements off), the search starts at 1
/--
info: solve_by_sat: summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 6 goal positions, 6 clauses
  N = 1: 89 variables, 686 clauses, _ s, no proof
  N = 2: 284 variables, 2.7k clauses, _ s, no proof
  N = 3: 570 variables, 6.3k clauses, _ s, no proof
  N = 4: 1.0k variables, 12.0k clauses, _ s, no proof
  N = 5: 1.4k variables, 19.2k clauses, _ s, proof with 5 nodes
  the proof is minimal: no proof with fewer than 5 nodes exists in the class
  total _ s
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.refinements false in
example (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : P ∧ Q ∧ R := by
  solve_by_sat []

/-! ### s(root) = ∞: the search ends at once -/

/--
error: solve_by_sat: no proof with at most 10 nodes exists in the class
solve_by_sat: summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 2 goal positions, 1 clauses
  node bounds: no proof tree exists at any N
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (P : Prop) : P := by
  solve_by_sat []

/--
info: solve_by_sat: cases: elimination clauses False.elim 1; 0 case positions
---
info: solve_by_sat: early exit (node bounds): no proof tree exists at any N
---
error: solve_by_sat: no proof with at most 10 nodes exists in the class
solve_by_sat: summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 2 goal positions, 1 clauses
  node bounds: no proof tree exists at any N
  total _ s
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.verbose true in
example : False := by
  solve_by_sat []

/-! ### Without feedback, the messages are milestone 9's -/

/-- error: solve_by_sat: no proof with at most 2 nodes exists in the class -/
#guard_msgs in
set_option solve_by_sat.feedback false in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat [] (maxNodes := 2)

#guard_msgs in
set_option solve_by_sat.feedback false in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat []

/-! ### The proof found by the search is the least: checked against each N by hand -/

set_option solve_by_sat.feedback false in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat [] (nodes := 3)

/-- error: solve_by_sat: no proof with at most 2 nodes exists in the class -/
#guard_msgs in
set_option solve_by_sat.feedback false in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat [] (nodes := 2)
