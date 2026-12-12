-- 10d-fix step 2.2: finding 1, with `lastExactInfo`'s reasons for each attempt
import SolveBySat

set_option Elab.async false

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

-- the hypothesis unnamed (inaccessible)
theorem myAddZero' (x : ℕ) : myAdd x zero = x := by
  induction x with
  | zero   => exact myZeroAdd zero
  | succ n => solve_by_sat [mySuccAdd] (nodes := 4)

#eval show IO Unit from do IO.println s!"unnamed: {← SolveBySat.lastExactInfo.get}"

-- the hypothesis named
theorem myAddZero'' (x : ℕ) : myAdd x zero = x := by
  induction x with
  | zero   => exact myZeroAdd zero
  | succ n ih => solve_by_sat [mySuccAdd] (nodes := 4)

#eval show IO Unit from do IO.println s!"named: {← SolveBySat.lastExactInfo.get}"
