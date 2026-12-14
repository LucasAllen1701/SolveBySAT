/-
Milestone 10, stage 10a (M10_PLAN 2.5): the heartbeat message.

When a call runs out of heartbeats, the error says that `solve_by_sat` ran out of heartbeats, at which N and while
doing what (compiling, encoding, solving, decoding), the CNF size so far, how to raise the limit, and that a smaller H,
a smaller N or fewer options reduce the cost. Heartbeats do not depend on the machine; the time limit is 0 (none) or
300 s, far above these calls, except in the last case, which runs under every default (60 s).

Since 10b (M10_PLAN 7.2) the limits are compiled counts: `run_all.sh` runs this file with the package's shared library
as a plugin, as users run the tactic (interpreted, the encoding costs about 37 times more heartbeats). And with a time
limit (`timeout > 0`) the encoding's heartbeats are not counted (7.2, decision 1); with `timeout = 0` they are.
The windows, compiled, on this goal with `timeout = 0`: the compiler runs out below about 75 thousand, N = 1's encoding
between about 75 and 200, N = 2's between about 200 and 1100.

Run: `lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so Test/M10Heartbeats.lean` (or `lake lean`) —
success means no errors.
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
pin_option solve_by_sat.timeout 0
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest false

/-! ### While compiling -/

/--
error: solve_by_sat: ran out of heartbeats while compiling; no CNF was built yet.
The limit is maxHeartbeats = 40 (thousands); raise it with `set_option maxHeartbeats <n> in` before the declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options reduce the cost.
-/
#guard_msgs in
set_option maxHeartbeats 40 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  set_option solve_by_sat.byCases true in solve_by_sat [Nat.lt_or_lt_of_ne]

/-! ### While encoding, at the second N (no time limit: the encoding's heartbeats count) -/

/--
error: solve_by_sat: ran out of heartbeats at N = 2, while encoding; the largest CNF so far has 1.8k variables and 5.9k clauses (N = 1).
The limit is maxHeartbeats = 500 (thousands); raise it with `set_option maxHeartbeats <n> in` before the declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options reduce the cost.
-/
#guard_msgs in
set_option maxHeartbeats 500 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  set_option solve_by_sat.byCases true in solve_by_sat [Nat.lt_or_lt_of_ne]

-- the same call with `(timeout := 0)` given (7.2, decision 1: with no time limit nothing else bounds the encoding)
/--
error: solve_by_sat: ran out of heartbeats at N = 2, while encoding; the largest CNF so far has 1.8k variables and 5.9k clauses (N = 1).
The limit is maxHeartbeats = 500 (thousands); raise it with `set_option maxHeartbeats <n> in` before the declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options reduce the cost.
-/
#guard_msgs in
set_option maxHeartbeats 500 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  set_option solve_by_sat.byCases true in solve_by_sat [Nat.lt_or_lt_of_ne] (timeout := 0)

/-! ### With a time limit the encoding's heartbeats are not counted (M10_PLAN 7.2, decision 1)

The same call and limit with `(timeout := 300)` gets past N = 2 to N = 7, where its proof is (N = 1 to 6 answered no
proof). What still counts there: compiling, reading the solver's answer (a model of 1.3M variables at N = 7) and
decoding. The limit is checked after the solver in the N search, so the message names the solving stage. -/

/--
error: solve_by_sat: ran out of heartbeats at N = 7, while solving; the largest CNF so far has 1.3M variables and 10.5M clauses (N = 7).
The limit is maxHeartbeats = 500 (thousands); raise it with `set_option maxHeartbeats <n> in` before the declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options reduce the cost.
-/
#guard_msgs in
set_option maxHeartbeats 500 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  set_option solve_by_sat.byCases true in solve_by_sat [Nat.lt_or_lt_of_ne] (timeout := 300)

/-! ### While decoding

With `(nodes := N)` the limit is not checked between the steps (below), so the decoder's own check stops it. -/

/--
error: solve_by_sat: ran out of heartbeats at N = 7, while decoding; the largest CNF so far has 1.3M variables and 10.5M clauses (N = 7).
The limit is maxHeartbeats = 5000 (thousands); raise it with `set_option maxHeartbeats <n> in` before the declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options reduce the cost.
-/
#guard_msgs in
set_option maxHeartbeats 5000 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  set_option solve_by_sat.byCases true in solve_by_sat [Nat.lt_or_lt_of_ne] (nodes := 7) (timeout := 300)

-- with `(nodes := N)` the call keeps milestone 9's behaviour: the limit is not checked between the (pure) encoding and
-- the solver, so the same call answers as it did before milestone 10 (NOTES.md, 10a, the heartbeat regression)
/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
set_option maxHeartbeats 500 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  set_option solve_by_sat.byCases true in solve_by_sat [Nat.lt_or_lt_of_ne] (nodes := 3)

-- with `(nodes := N)`, the limit reached in the compiler still gives the message
/--
error: solve_by_sat: ran out of heartbeats while compiling; no CNF was built yet.
The limit is maxHeartbeats = 40 (thousands); raise it with `set_option maxHeartbeats <n> in` before the declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options reduce the cost.
-/
#guard_msgs in
set_option maxHeartbeats 40 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  set_option solve_by_sat.byCases true in solve_by_sat [Nat.lt_or_lt_of_ne] (nodes := 3)

/-! ### A heartbeat error is not caught by `solve_by_sat!` (phase 2 would share the limit) -/

/--
error: solve_by_sat: ran out of heartbeats at N = 2, while encoding; the largest CNF so far has 1.8k variables and 5.9k clauses (N = 1).
The limit is maxHeartbeats = 500 (thousands); raise it with `set_option maxHeartbeats <n> in` before the declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options reduce the cost.
-/
#guard_msgs in
set_option maxHeartbeats 500 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  set_option solve_by_sat.byCases true in solve_by_sat! [Nat.lt_or_lt_of_ne]

/-! ### Under every default (M10_PLAN 7.2): proved at its least N, 7, within the time limit

Every option at the tactic's default, set explicitly (Lean's `maxHeartbeats` 200000, the time limit 60 s, `maxNodes`
10, feedback and suggestions on), with `byCases` as in 10a-2's measurement. Before 7.2 this call ran out of heartbeats
at N = 7 while encoding (`eval/m10/precompile/defaults.log`); it takes about 27 s on the milestone 10 machine. The
feedback lines (on the standard error stream here) and the times are checked with the times replaced by `_ s`. (10d-fix-2,
the changeover: `byCases` is set before the call, so the pinned call, pasted in its place, does not repeat it.) -/

/--
info: Try these:
  [apply] solve_by_sat [Nat.lt_or_lt_of_ne] (nodes := 7)
  [apply] exact Or.elim (Classical.em (a = b ∨ a < b ∨ b < a)) (fun x => x) fun x => Or.inr (Nat.lt_or_lt_of_ne fun a_1 => x (Or.inl a_1))
solve_by_sat: summary (N search up to maxNodes = 10, time limit 60 s):
  compiled in _ s: 39 goal positions, 69 clauses
  N = 1: 1.8k variables, 5.9k clauses, _ s, no proof
  N = 2: 16.0k variables, 85.7k clauses, _ s, no proof
  N = 3: 73.7k variables, 504k clauses, _ s, no proof
  N = 4: 215k variables, 1.5M clauses, _ s, no proof
  N = 5: 475k variables, 3.5M clauses, _ s, no proof
  N = 6: 835k variables, 6.3M clauses, _ s, no proof
  N = 7: 1.3M variables, 10.5M clauses, _ s, proof with 7 nodes
  the proof is minimal: no proof with fewer than 7 nodes exists in the class
  classical: byCases or byContra is on, so the proof may depend on `Classical.choice`
  total _ s
---
info: stderr:
solve_by_sat: N = 1: 1.8k variables, 5.9k clauses, solving…
solve_by_sat: N = 2: 16.0k variables, 85.7k clauses, solving…
solve_by_sat: N = 3: 73.7k variables, 504k clauses, solving…
solve_by_sat: N = 4: 215k variables, 1.5M clauses, solving…
solve_by_sat: N = 5: 475k variables, 3.5M clauses, solving…
solve_by_sat: N = 6: 835k variables, 6.3M clauses, solving…
solve_by_sat: N = 7: 1.3M variables, 10.5M clauses, solving…
-/
#guard_msgs in
#norm_msgs in
#stderr_msgs in
set_option maxHeartbeats 200000 in
set_option solve_by_sat.timeout 60 in
set_option solve_by_sat.maxNodes 10 in
set_option solve_by_sat.classical false in
set_option solve_by_sat.feedback true in
set_option solve_by_sat.suggest true in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  set_option solve_by_sat.byCases true in solve_by_sat [Nat.lt_or_lt_of_ne]
