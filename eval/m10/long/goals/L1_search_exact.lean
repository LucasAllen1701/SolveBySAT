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

set_option maxHeartbeats 0

theorem myAddAssoc (x y z : ℕ) : myAdd x (myAdd y z) = myAdd (myAdd x y) z := by
  induction z with
  | zero      => exact Eq.mpr (congrArg (fun y_1 => myAdd x (myAdd y zero) = y_1) (myAddZero (myAdd x y))) (congrArg (fun y => myAdd x y) (myAddZero y))
  | succ n ih =>
    exact Eq.trans (congrArg (fun y => myAdd x y) (myAddSucc n y)) (Eq.trans (myAddSucc (myAdd y n) x) (Eq.mpr (congrArg (fun y_1 => (myAdd x (myAdd y n)).succ = y_1) (myAddSucc n (myAdd x y))) (congrArg (fun y => y.succ) ih)))
