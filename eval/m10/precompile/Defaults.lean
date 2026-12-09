/-
10a-2 step 5 (M10_PLAN 7.1): the call as a user makes it, under every default (Lean's `maxHeartbeats` 200000, the
time limit 60 s, `maxNodes` 10): `Test/M10Heartbeats.lean`'s goal, whose least proof has 7 nodes (MEASURE.md).
Run compiled (`lake lean`) and interpreted (`lake env lean`).
-/
import SolveBySat

example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  solve_by_sat [Nat.lt_or_lt_of_ne] (byCases := true)

-- with the heartbeat limit off: the time limit alone
set_option maxHeartbeats 0 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  solve_by_sat [Nat.lt_or_lt_of_ne] (byCases := true)
