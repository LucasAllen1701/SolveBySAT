import SolveBySat

example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat [Nat.le_trans]

example (A B C : Prop) : (A → B) → (B → C) → A → C := by
  solve_by_sat

example (A B : Prop) : A ∨ B → B ∨ A := by
  solve_by_sat

