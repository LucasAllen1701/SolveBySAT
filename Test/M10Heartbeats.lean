/-
Milestone 10, stage 10a (M10_PLAN 2.5): the heartbeat message.

When a call runs out of heartbeats, the error says that `solve_by_sat` ran out of heartbeats, at which N and while
doing what (compiling, encoding, solving, decoding), the CNF size so far, how to raise the limit, and that a smaller H,
a smaller N or fewer options reduce the cost. Heartbeats do not depend on the machine; the time limit is 0 (none) or
300 s, far above these calls.

Run: `lake env lean Test/M10Heartbeats.lean` — success means no errors.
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
The limit is maxHeartbeats = 300 (thousands); raise it with `set_option maxHeartbeats <n> in` before the declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options reduce the cost.
-/
#guard_msgs in
set_option maxHeartbeats 300 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  solve_by_sat [Nat.lt_or_lt_of_ne] (byCases := true)

/-! ### While encoding, at the second N -/

/--
error: solve_by_sat: ran out of heartbeats at N = 2, while encoding; the largest CNF so far has 1.8k variables and 5.9k clauses (N = 1).
The limit is maxHeartbeats = 20000 (thousands); raise it with `set_option maxHeartbeats <n> in` before the declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options reduce the cost.
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  solve_by_sat [Nat.lt_or_lt_of_ne] (byCases := true)

-- the same with a time limit (the encoding runs as a task; its heartbeats are added to the call's)
/--
error: solve_by_sat: ran out of heartbeats at N = 2, while encoding; the largest CNF so far has 1.8k variables and 5.9k clauses (N = 1).
The limit is maxHeartbeats = 20000 (thousands); raise it with `set_option maxHeartbeats <n> in` before the declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options reduce the cost.
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  solve_by_sat [Nat.lt_or_lt_of_ne] (timeout := 300) (byCases := true)

-- with `(nodes := N)` the call keeps milestone 9's behaviour: the limit is not checked between the (pure) encoding and
-- the solver, so the same call answers as it did before milestone 10 (NOTES.md, 10a, the heartbeat regression)
/-- error: solve_by_sat: no proof with at most 3 nodes exists in the class -/
#guard_msgs in
set_option maxHeartbeats 20000 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  solve_by_sat [Nat.lt_or_lt_of_ne] (nodes := 3) (byCases := true)

-- with `(nodes := N)`, the limit reached in the compiler still gives the message
/--
error: solve_by_sat: ran out of heartbeats while compiling; no CNF was built yet.
The limit is maxHeartbeats = 300 (thousands); raise it with `set_option maxHeartbeats <n> in` before the declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options reduce the cost.
-/
#guard_msgs in
set_option maxHeartbeats 300 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  solve_by_sat [Nat.lt_or_lt_of_ne] (nodes := 3) (byCases := true)

/-! ### A heartbeat error is not caught by `solve_by_sat!` (phase 2 would share the limit) -/

/--
error: solve_by_sat: ran out of heartbeats at N = 2, while encoding; the largest CNF so far has 1.8k variables and 5.9k clauses (N = 1).
The limit is maxHeartbeats = 20000 (thousands); raise it with `set_option maxHeartbeats <n> in` before the declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options reduce the cost.
-/
#guard_msgs in
set_option maxHeartbeats 20000 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  solve_by_sat! [Nat.lt_or_lt_of_ne] (byCases := true)
