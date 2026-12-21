import SolveBySat

inductive myNat where
| zero : myNat
| succ : myNat → myNat

notation "ℕ" => myNat

open myNat

#check Nat.add

def myAdd : ℕ → ℕ → ℕ
| zero,   y => y
| succ x, y => succ (myAdd x y)

def myMul : ℕ → ℕ → ℕ
| zero,   y => zero
| succ x, y => myAdd (myMul x y) y


--Addition

@[solve_by_sat]
theorem myZeroAdd (x : ℕ) : myAdd zero x = x := rfl

@[solve_by_sat]
theorem mySuccAdd (x y : ℕ) : myAdd (succ x) y = succ (myAdd x y) := rfl

example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  exact Nat.le_trans (Nat.le_trans h1 h2) h3

example: ∃ a b: Int, a + b = 5 := by sorry
  --solve_by_sat --fails

@[solve_by_sat]
theorem myAddZero (x : ℕ) : myAdd x zero = x := by
  induction x with
  | zero      => exact myZeroAdd zero
  | succ n ih => exact (fun x y z h₁ h₂ => Eq.trans h₁ h₂) (myAdd n.succ zero) (myAdd n zero).succ n.succ (mySuccAdd n zero) ((fun a b h => congrArg (fun y => y.succ) h) (myAdd n zero) n ih)

theorem myAddSucc (x y : ℕ) : myAdd y (succ x) = succ (myAdd y x) := by
  induction y with
  | zero      => exact Eq.mpr (congrArg (fun y => myAdd zero x.succ = y) (congrArg (fun y => y.succ) (myZeroAdd x))) (myZeroAdd x.succ)
  | succ n ih => exact Eq.mpr (congrArg (fun y => myAdd n.succ x.succ = y) (congrArg (fun y => y.succ) (Eq.mpr (congrArg (fun y => myAdd n.succ x = y) ih) (mySuccAdd n x)))) (mySuccAdd n x.succ)

theorem myAddComm (x y : ℕ) : myAdd x y = myAdd y x := by
  induction x with
  | zero      => exact Eq.mpr (congrArg (fun y_1 => myAdd zero y = y_1) (myAddZero y)) (myZeroAdd y)
  | succ n ih => exact Eq.mpr (congrArg (fun y_1 => myAdd n.succ y = y_1) (Eq.mpr (congrArg (fun y_1 => myAdd y n.succ = y_1) (congrArg (fun y => y.succ) ih)) (myAddSucc n y))) (mySuccAdd n y)

theorem myAddAssoc (x y z : ℕ) : myAdd x (myAdd y z) = myAdd (myAdd x y) z := by
  induction z with
  | zero      => exact Eq.mpr (congrArg (fun y_1 => myAdd x (myAdd y zero) = y_1) (myAddZero (myAdd x y))) (congrArg (fun y => myAdd x y) (myAddZero y))
  | succ n ih =>
    --solve_by_sat [myAddSucc] (maxNodes := 12) (timeout := 180)
    have h1 : myAdd x (myAdd y (succ n)) = succ (myAdd x (myAdd y n)) := by
      exact Eq.trans (congrArg (fun y => myAdd x y) (myAddSucc n y)) (myAddSucc (myAdd y n) x)
    exact Eq.mpr (congrArg (fun y_1 => myAdd x (myAdd y n.succ) = y_1) (Eq.mpr (congrArg (fun y_1 => myAdd (myAdd x y) n.succ = y_1) (congrArg (fun y => y.succ) ih)) (myAddSucc n (myAdd x y)))) h1
    --rw [myAddSucc, myAddSucc, myAddSucc, ih] --solve_by_sat fails here.

@[solve_by_sat]
theorem mySuccNeqZero (x : ℕ) : succ x ≠ zero := by
  cases x with
  | zero   => intro h; cases h
              --solve_by_sat! --Can solve_by_sat close these goals?
  | succ n => intro h; cases h

@[solve_by_sat]
theorem mySuccInj (x y : ℕ) : succ x = succ y → x = y := by
  match x, y with
  | zero, zero => exact fun a => Eq.refl zero--exact Eq.refl zero --solve_by_sat gets this straight away.
  | zero, succ n => intro h; cases h --Can solve_by_sat! get this goal?
  | succ m, zero => intro h; cases h --Can solve_by_sat! get this goal?
  | succ m, succ n => intro h; cases h; rfl --Can solve_by_sat! get this goal?


--Multiplication

theorem myZeroMul (x : ℕ) : myMul zero x = zero := rfl
theorem mySuccMul (x y : ℕ) : myMul (succ x) y = myAdd (myMul x y) y := rfl
theorem myOneMul (x : ℕ) : myMul (succ zero) x = x := rfl

@[solve_by_sat]
theorem myMulZero (x : ℕ) : myMul x zero = zero := by
  induction x with
  | zero     => exact myZeroMul zero
  |succ n ih => --rw [mySuccMul, ih, myAddZero]
    exact Eq.trans (mySuccMul n zero) (Eq.trans (myAddZero (myMul n zero)) ih)

theorem myMulOne (x : ℕ) : myMul x (succ zero) = x := by
  induction x with
  | zero      => exact myZeroMul zero.succ
  | succ n ih => --rw [mySuccMul, ih, myAddSucc, myAddZero]
    exact Eq.trans (mySuccMul n zero.succ) (Eq.trans (myAddSucc zero (myMul n zero.succ)) (congrArg (fun y => y.succ) (Eq.trans (myAddZero (myMul n zero.succ)) ih)))
    --solve_by_sat [mySuccMul, myAddSucc, myAddZero] got it!!

set_option maxHeartbeats 0

theorem myMulSucc (x y : ℕ) : myMul x (succ y) = myAdd (myMul x y) x := by
  induction x with
  | zero      => --solve_by_sat [myZeroMul, myZeroAdd]
    exact Eq.mpr (congrArg (fun y_1 => myMul zero y.succ = y_1) (Eq.trans (congrArg (fun y => myAdd y zero) (myZeroMul y)) (myZeroAdd zero))) (myZeroMul y.succ)
  | succ n ih =>
    solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm] (maxNodes := 16) (timeout := 3600)
