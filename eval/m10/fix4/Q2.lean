import SolveBySat

-- Q2 (M10_PLAN 7.8.1): `myNat.succ.inj` is accepted when listed, over Test2.lean's `myNat`.
inductive myNat where
| zero : myNat
| succ : myNat → myNat

notation "ℕ" => myNat

open myNat

#check @myNat.succ.inj

example (m n : ℕ) : succ m = succ n → m = n := by
  solve_by_sat only [myNat.succ.inj]
