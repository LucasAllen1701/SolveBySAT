import SolveBySat
set_option maxHeartbeats 0

example (P Q R : Prop) (h1 : P → Q) (h2 : Q → R) (p : P) : R := by
  solve_by_sat [] (timeout := 120)
