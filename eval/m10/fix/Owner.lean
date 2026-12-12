-- 10d-fix step 2.1: the owner's file (TESTING.md, findings 1 and 2)
import SolveBySat

inductive myNat where
| zero : myNat
| succ : myNat → myNat

notation "ℕ" => myNat

open myNat

def myAdd : ℕ → ℕ → ℕ
| zero,   y => y
| succ x, y => succ (myAdd x y)

theorem myZeroAdd (x : ℕ) : myAdd zero x = x := rfl
theorem mySuccAdd (x y : ℕ) : myAdd (succ x) y = succ (myAdd x y) := rfl

theorem myAddZero (x : ℕ) : myAdd x zero = x := by
  solve_by_sat! [myZeroAdd, mySuccAdd]

theorem myAddZero' (x : ℕ) : myAdd x zero = x := by
  induction x with
  | zero   => exact myZeroAdd zero
  | succ n => solve_by_sat [mySuccAdd] (nodes := 4)

theorem myAddSucc (x y : ℕ) : myAdd x (succ y) = succ (myAdd x y) := by
  solve_by_sat! [myZeroAdd, mySuccAdd, myAddZero]

theorem myAddComm (x y : ℕ) : myAdd x y = myAdd y x := by
  solve_by_sat! [myZeroAdd, mySuccAdd, myAddZero]
