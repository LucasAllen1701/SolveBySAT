-- 10d-fix step 2.3: a probe file (lsp_probe.py)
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
  induction x with
  | zero => rfl
  | succ n ih => exact (mySuccAdd n zero).trans (congrArg succ ih)


theorem myAddComm (x y : ℕ) : myAdd x y = myAdd y x := by
  solve_by_sat [myZeroAdd, mySuccAdd, myAddZero] (nodes := 10) (timeout := 1) (rewriteMiddle := true) (induction := true)
