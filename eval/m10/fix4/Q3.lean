import SolveBySat

-- Q3 (M10_PLAN 7.8.1): `myPow.eq_1` and `myPow.eq_2` are accepted when listed, over Test2.lean's definitions.
inductive myNat where
| zero : myNat
| succ : myNat → myNat

notation "ℕ" => myNat

open myNat

def myAdd : ℕ → ℕ → ℕ
| zero,   y => y
| succ x, y => succ (myAdd x y)

def myMul : ℕ → ℕ → ℕ
| zero,   y => zero
| succ x, y => myAdd (myMul x y) y

def myPow : ℕ → ℕ → ℕ
| y,   zero => succ zero
| y, succ x => myMul (myPow y x) y

-- the check itself
example (a : ℕ) : myPow a zero = succ zero := by
  solve_by_sat only [myPow.eq_1]

-- the second equation, listed
example (a b : ℕ) : myPow a (succ b) = myMul (myPow a b) a := by
  solve_by_sat only [myPow.eq_2]

-- both listed together
example (a : ℕ) : myPow a zero = succ zero := by
  solve_by_sat only [myPow.eq_1, myPow.eq_2]

#check @myPow.eq_1
#check @myPow.eq_2
