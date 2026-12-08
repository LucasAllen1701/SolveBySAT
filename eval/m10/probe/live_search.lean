import SolveBySat
set_option maxHeartbeats 0

example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  solve_by_sat [Nat.lt_or_lt_of_ne] (timeout := 30) (byCases := true)
