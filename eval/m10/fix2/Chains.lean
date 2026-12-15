/-
10d-fix-2 step 9 (M10_PLAN 7.6.5, pre-registered): can one call find a chain of four or five rewrites?

The definitions and proved lemmas of the owner's `eval/m10/owner/Test1.lean` (md5 eeba08ca5cd074cd341d08e0d85c2415),
copied as they are, and group W: the `succ` cases of four of the owner's goals, each stated as a theorem with its
induction hypothesis `ih` as a hypothesis, with the lemmas of the owner's own calls and the call of 7.6.5, the defaults
with `(maxNodes := 14) (timeout := 900)`. After the goals, `check_W*` re-proves each owner's theorem by induction and
checks, with `guard_target =ₐ` and `guard_hyp ih :ₐ` (equal up to bound variable names), that its `succ` case is the
goal stated, with the same `ih`.

`eval/m10/fix2/chains_run.py` runs each goal alone (the other calls replaced by `sorry`), compiled, under the 24 GB
cap, and `eval/m10/fix2/chains_report.py` writes `CHAINS.md`.
-/
import SolveBySat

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

theorem myZeroAdd (x : ℕ) : myAdd zero x = x := rfl
theorem mySuccAdd (x y : ℕ) : myAdd (succ x) y = succ (myAdd x y) := rfl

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

theorem myZeroMul (x : ℕ) : myMul zero x = zero := rfl
theorem mySuccMul (x y : ℕ) : myMul (succ x) y = myAdd (myMul x y) y := rfl
theorem myOneMul (x : ℕ) : myMul (succ zero) x = x := rfl

theorem myMulZero (x : ℕ) : myMul x zero = zero := by
  induction x with
  | zero     => exact myZeroMul zero
  |succ n ih => --rw [mySuccMul, ih, myAddZero]
    exact Eq.trans (mySuccMul n zero) (Eq.trans (myAddZero (myMul n zero)) ih)

theorem myMulSucc (x y : ℕ) : myMul x (succ y) = myAdd (myMul x y) x := by
  induction x with
  | zero      => --solve_by_sat [myZeroMul, myZeroAdd]
    exact Eq.mpr (congrArg (fun y_1 => myMul zero y.succ = y_1) (Eq.trans (congrArg (fun y => myAdd y zero) (myZeroMul y)) (myZeroAdd zero))) (myZeroMul y.succ)
  | succ n ih =>
    -- left side: unfold myMul, then pull out succ (about 3 nodes)
    have hL : myMul (succ n) (succ y) = succ (myAdd (myMul n (succ y)) y) := by
      exact Eq.trans (mySuccMul n y.succ) (myAddSucc y (myMul n y.succ))
    -- right side: the same (about 5 nodes)
    have hR : myAdd (myMul (succ n) y) (succ n) = succ (myAdd (myAdd (myMul n y) y) n) := by
      exact Eq.trans (congrArg (fun y => myAdd y n.succ) (mySuccMul n y)) (myAddSucc n (myAdd (myMul n y) y))
    -- swap y and n inside the sum: assoc, comm, assoc (about 7 nodes)
    have hC : myAdd (myAdd (myMul n y) y) n = myAdd (myAdd (myMul n y) n) y := by
      exact Eq.trans (Eq.trans (myAddComm (myAdd (myMul n y) y) n) (myAddAssoc n (myMul n y) y)) (congrArg (fun y_1 => myAdd y_1 y) (myAddComm n (myMul n y)))
    -- use ih, then hC (about 5 nodes, only the hypotheses above)
    have hM : myAdd (myMul n (succ y)) y = myAdd (myAdd (myMul n y) y) n := by
      exact Eq.mpr (congrArg (fun y_1 => myAdd (myMul n y.succ) y = y_1) hC) (congrArg (fun y_1 => myAdd y_1 y) ih)
    -- put it together (about 7 nodes)
    exact Eq.trans hL (Eq.mpr (congrArg (fun y_1 => (myAdd (myMul n y.succ) y).succ = y_1) hR) (congrArg (fun y => y.succ) hM))
    --rw [mySuccMul, mySuccMul, myAddSucc, myAddSucc, ←myAddAssoc, myAddComm y n, myAddAssoc, ih]

theorem myDistrib (x y z : ℕ) : myMul x (myAdd y z) = myAdd (myMul x y) (myMul x z) := by
  induction z with
  | zero      => exact Eq.mpr (congrArg (fun y_1 => myMul x (myAdd y zero) = y_1) (congrArg (fun y_1 => myAdd (myMul x y) y_1) (myMulZero x))) (Eq.mpr (congrArg (fun y_1 => myMul x (myAdd y zero) = y_1) (myAddZero (myMul x y))) (congrArg (fun y => myMul x y) (myAddZero y)))
                 -- solve_by_sat [myAddZero, myMulZero] gets this quickly
  | succ n ih => rw [myAddSucc, myMulSucc, myMulSucc, ih, myAddAssoc]
                 --solve_by_sat [myAddSucc, myMulSucc, myAddAssoc] --resource exhausted (error code: 12, not enough memory)

/-! ### Group W -/

-- W1 `myAddAssoc`, the owner's `rw` chain: 4 rewrites
theorem W1 (x y n : ℕ) (ih : myAdd x (myAdd y n) = myAdd (myAdd x y) n) :
    myAdd x (myAdd y (succ n)) = myAdd (myAdd x y) (succ n) := by
  solve_by_sat [myAddSucc] (maxNodes := 14) (timeout := 900)

-- W2 `myMulSucc`: 8 rewrites
theorem W2 (y n : ℕ) (ih : myMul n (succ y) = myAdd (myMul n y) n) :
    myMul (succ n) (succ y) = myAdd (myMul (succ n) y) (succ n) := by
  solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm] (maxNodes := 14) (timeout := 900)

-- W3 `myDistrib`: 5 rewrites
theorem W3 (x y n : ℕ) (ih : myMul x (myAdd y n) = myAdd (myMul x y) (myMul x n)) :
    myMul x (myAdd y (succ n)) = myAdd (myMul x y) (myMul x (succ n)) := by
  solve_by_sat [myAddSucc, myMulSucc, myAddAssoc] (maxNodes := 14) (timeout := 900)

-- W4 `myMulAssoc`: 4 rewrites
theorem W4 (x y n : ℕ) (ih : myMul x (myMul y n) = myMul (myMul x y) n) :
    myMul x (myMul y (succ n)) = myMul (myMul x y) (succ n) := by
  solve_by_sat [myMulSucc, myDistrib] (maxNodes := 14) (timeout := 900)

/-! ### Each goal is the `succ` case of the owner's theorem, with the same `ih` -/

theorem check_W1 (x y z : ℕ) : myAdd x (myAdd y z) = myAdd (myAdd x y) z := by
  induction z with
  | zero => exact myAddAssoc x y zero
  | succ n ih =>
    guard_target =ₐ myAdd x (myAdd y (succ n)) = myAdd (myAdd x y) (succ n)
    guard_hyp ih :ₐ myAdd x (myAdd y n) = myAdd (myAdd x y) n
    exact W1 x y n ih

theorem check_W2 (x y : ℕ) : myMul x (succ y) = myAdd (myMul x y) x := by
  induction x with
  | zero => exact myMulSucc zero y
  | succ n ih =>
    guard_target =ₐ myMul (succ n) (succ y) = myAdd (myMul (succ n) y) (succ n)
    guard_hyp ih :ₐ myMul n (succ y) = myAdd (myMul n y) n
    exact W2 y n ih

theorem check_W3 (x y z : ℕ) : myMul x (myAdd y z) = myAdd (myMul x y) (myMul x z) := by
  induction z with
  | zero => exact myDistrib x y zero
  | succ n ih =>
    guard_target =ₐ myMul x (myAdd y (succ n)) = myAdd (myMul x y) (myMul x (succ n))
    guard_hyp ih :ₐ myMul x (myAdd y n) = myAdd (myMul x y) (myMul x n)
    exact W3 x y n ih

-- the owner's `myMulAssoc`, whose `succ` case is W4
theorem check_W4 (x y z : ℕ) : myMul x (myMul y z) = myMul (myMul x y) z := by
  induction z with
  | zero => exact Eq.mpr (congrArg (fun y_1 => myMul x (myMul y zero) = y_1) (myMulZero (myMul x y))) (Eq.trans (congrArg (fun y => myMul x y) (myMulZero y)) (myMulZero x))
  | succ n ih =>
    guard_target =ₐ myMul x (myMul y (succ n)) = myMul (myMul x y) (succ n)
    guard_hyp ih :ₐ myMul x (myMul y n) = myMul (myMul x y) n
    exact W4 x y n ih
