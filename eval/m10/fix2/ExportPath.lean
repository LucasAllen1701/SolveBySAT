import SolveBySat
example (p q : Prop) (hp : p) (h : p → q) : q := by
  solve_by_sat_export "exportpath_probe.cnf" (nodes := 2)
  exact h hp
