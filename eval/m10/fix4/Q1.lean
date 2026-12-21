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

theorem myMulComm (x y : ℕ) : myMul x y = myMul y x := by
  induction y with
  | zero      => exact Eq.mpr (congrArg (fun y => myMul x zero = y) (myZeroMul x)) (myMulZero x)
                  --solve_by_sat [myZeroMul, myMulZero] gets this straight away.
  | succ n ih => exact Eq.trans (myMulSucc x n) (Eq.mpr (congrArg (fun y => myAdd (myMul x n) x = y) (mySuccMul n x)) (congrArg (fun y => myAdd y x) ih))
                  --solve_by_sat [mySuccMul, myMulSucc] also gets this straight away

theorem myDistrib (x y z : ℕ) : myMul x (myAdd y z) = myAdd (myMul x y) (myMul x z) := by
  induction z with
  | zero      => exact Eq.mpr (congrArg (fun y_1 => myMul x (myAdd y zero) = y_1) (congrArg (fun y_1 => myAdd (myMul x y) y_1) (myMulZero x))) (Eq.mpr (congrArg (fun y_1 => myMul x (myAdd y zero) = y_1) (myAddZero (myMul x y))) (congrArg (fun y => myMul x y) (myAddZero y)))
                 -- solve_by_sat [myAddZero, myMulZero] gets this quickly
  | succ n ih => rw [myAddSucc, myMulSucc, myMulSucc, ih, myAddAssoc]
                 --solve_by_sat [myAddSucc, myMulSucc, myAddAssoc] fails

theorem myRightDistrib (x y z : ℕ) : myMul (myAdd x y) z = myAdd (myMul x z) (myMul y z) := by
  rw [myMulComm, myDistrib, myMulComm, myMulComm z y]
  -- solve_by_sat [myMulComm, myDistrib] fails

theorem myMulAssoc (x y z : ℕ) : myMul x (myMul y z) = myMul (myMul x y) z := by
  induction z with
  | zero      => exact Eq.mpr (congrArg (fun y_1 => myMul x (myMul y zero) = y_1) (myMulZero (myMul x y))) (Eq.trans (congrArg (fun y => myMul x y) (myMulZero y)) (myMulZero x))
                 --solve_by_sat [myMulZero] gets this straight away.
  | succ n ih => rw [myMulSucc, myMulSucc, myDistrib, ih]
                 --solve_by_sat [myMulSucc, myDistrib] fails


--Advanced addition

@[solve_by_sat]
theorem my_add_right_cancel (a b n : ℕ) : myAdd a n = myAdd b n → a = b := by
  induction n with
  | zero      => exact fun a_1 => Eq.trans (Eq.trans (Eq.symm (myAddZero a)) a_1) (myAddZero b)
              --solve_by_sat gets this straight away. (note myAddZero is tagged with @[solve_by_sat])
  | succ x ih => --solve_by_sat [myAddSucc] failed, can we do this one as well? (Added later: yes we can.)
                 exact fun a_1 => ih (mySuccInj (myAdd a x) (myAdd b x) (Eq.trans (Eq.symm (myAddSucc x a)) (Eq.trans a_1 (myAddSucc x b))))
                 --solve_by_sat only [myAddSucc, mySuccInj] works!

theorem my_add_left_cancel (a b n : ℕ) : myAdd n a = myAdd n b → a = b := by
  exact fun a_1 => my_add_right_cancel a b n (Eq.trans (Eq.trans (myAddComm a n) a_1) (myAddComm n b))
  --solve_by_sat [myAddComm] works! It takes a little while (my_add_right_cancel is tagged)

theorem my_add_left_eq_self (x y : ℕ) : myAdd x y = y → x = zero := by
  exact fun a => my_add_right_cancel x zero y (Eq.mpr (congrArg (fun y_1 => myAdd x y = y_1) (myZeroAdd y)) a)
  --solve_by_sat works straight away! (my_add_right_cancel and myZeroAdd are tagged)

theorem my_add_right_eq_self (x y : ℕ) : myAdd x y = x → y = zero := by
  exact fun a => my_add_left_cancel y zero x (Eq.mpr (congrArg (fun y_1 => myAdd x y = y_1) (myAddZero x)) a)
  --solve_by_sat [my_add_left_cancel] works stright away
  --solve_by_sat fails.

@[solve_by_sat]
theorem my_add_right_eq_zero (a b : ℕ) : myAdd a b = zero → a = zero := by
  intro g
  induction b with
  | zero => exact my_add_right_cancel a zero zero (Eq.mpr (congrArg (fun y => myAdd a zero = y) (myAddZero zero)) g)
            --solve_by_sat works straight away (theorems in the proof are tagged)
  | succ n ih => exact False.elim (mySuccNeqZero (myAdd a n) (Eq.trans (Eq.symm (myAddSucc n a)) g)) --solve_by_sat [myAddSucc] works!
                  -- apply ih; rw [myAddSucc] at g; exact False.elim (mySuccNeqZero (myAdd a n) g) --(solve_by_sat succeeds on the exact)
                  --solve_by_sat failed

theorem my_add_left_eq_zero (a b : ℕ) : myAdd a b = zero → b = zero := by
  exact fun a_1 => my_add_right_eq_zero b a (Eq.trans (myAddComm b a) a_1) --solve_by_sat [myAddComm] Works! Pretty much straight away.


--Advanced multiplication

def myLeq (a b : ℕ) := ∃ (c : ℕ), b = myAdd a c

theorem my_mul_le_mul_right (a b t : ℕ) (h : myLeq a b) : myLeq (myMul a t) (myMul b t) := by
  unfold myLeq
  rcases h with ⟨d, h⟩
  exact Exists.intro (myMul d t) (Eq.trans (congrArg (fun y => myMul y t) h) (myRightDistrib a d t))
  -- solve_by_sat [myRightDistrib] worked for the final line!
  -- apply Exists.intro (myMul d t)
  -- rw [←myRightDistrib, h]

@[solve_by_sat]
theorem my_mul_left_ne_zero (a b : ℕ) (h : myMul a b ≠ zero) : b ≠ zero := by
  exact fun a_1 => h (Eq.trans (congrArg (fun y => myMul a y) a_1) (myMulZero a))
  --solve_by_sat gets this straight away (myMulZero is tagged with @[solve_by_sat].)

theorem my_eq_succ_of_ne_zero (a : ℕ) (ha : a ≠ zero) : ∃ n, a = succ n := by
  --solve_by_sat! worked! Took a little while
  exact rec (motive := fun a => (a = zero → False) → ∃ n, a = n.succ) (fun ha => False.elim (ha (Eq.refl zero))) (fun a a_ih ha => Exists.intro a (Eq.refl a.succ)) a ha
  -- match a with
  -- | zero   => exact False.elim (ha (Eq.refl zero)) --solve_by_sat works straight away
  -- | succ n => exact Exists.intro n (Eq.refl n.succ) --solve_by_sat works straight away

@[solve_by_sat]
theorem my_one_le_of_ne_zero (a : ℕ) (ha : a ≠ zero) : myLeq (succ zero) a := by
  match a with
  | zero   => exact False.elim (ha (Eq.refl zero)) --solve_by_sat gets this straight away
  | succ n => unfold myLeq
              exact Exists.intro n (Eq.mpr (congrArg (fun y => n.succ = y) (mySuccAdd zero n)) (congrArg (fun y => y.succ) (Eq.symm (myZeroAdd n))))
              --solve_by_sat [mySuccAdd, myZeroAdd] works! After unfolding the definition.

theorem my_le_mul_right (a b : ℕ) (h : myMul a b ≠ zero) : myLeq a (myMul a b) := by
  have s_1 : b ≠ zero := by exact fun a_1 => my_mul_left_ne_zero a b (fun a => h a) a_1  --Straight away
  match a with
  | zero   => exact False.elim (h (myZeroMul b)) --solve_by_sat [myZeroMul] works straight away
  | succ n =>
    match b with
    | zero   => exact False.elim (s_1 (Eq.refl zero)) --solve_by_sat works straight away
    | succ m => unfold myLeq
                exact Exists.intro (myMul m n.succ) (Eq.mpr (congrArg (fun y => myMul n.succ m.succ = y) (Eq.mpr (congrArg (fun y => myAdd n.succ (myMul m n.succ) = y) (mySuccMul m n.succ)) (myAddComm n.succ (myMul m n.succ)))) (myMulComm n.succ m.succ))
                --solve_by_sat [myAddComm, myMulComm, mySuccMul] works! Need to unfold myLeq first

theorem my_mul_right_eq_one (x y : ℕ) (h : myMul x y = succ zero) : x = succ zero := by
  have s : myLeq x (myMul x y) := by exact my_le_mul_right x y fun a => mySuccNeqZero zero (Eq.trans (Eq.symm h) a)
  match x with
  | zero   => exact Eq.trans (Eq.symm (myZeroMul y)) h --solve_by_sat [myZeroMul] works
  | succ m => rcases s with ⟨d, hd⟩
              --solve_by_sat [mySuccAdd] fails at this line
              rw [mySuccAdd, h] at hd
              --solve_by_sat works here
              exact congrArg (fun y => y.succ) (my_add_right_eq_zero m d (mySuccInj (myAdd m d) zero (Eq.symm hd)))

theorem my_mul_eq_zero (a b : ℕ) (h : myMul a b = zero) : a = zero ∨ b = zero := by
  --solve_by_sat fails
  match b with
  | zero   => exact Or.inr (Eq.refl zero) --solve_by_sat works straight away
  | succ n => exact Or.inl (my_add_left_eq_zero (myMul a n) a (Eq.trans (Eq.symm (myMulSucc a n)) h))
              -- solve_by_sat [myMulSucc, my_add_left_eq_zero] works!

--Note that we move this theorem from just above my_mul_eq_zero to just below
theorem my_mul_ne_zero (a b : ℕ) (ha : a ≠ zero) (hb : b ≠ zero) : myMul a b ≠ zero := by
  --solve_by_sat fails
  exact fun a_1 => Or.elim (my_mul_eq_zero a b a_1) (fun x => ha x) fun x => hb x
  --solve_by_sat only [my_mul_eq_zero] solves this stright away

theorem my_mul_left_cancel (a b c : ℕ) (ha : a ≠ zero) (h : myMul a b = myMul a c) : b = c := by
  induction b generalizing c with
  | zero =>
    cases c with
    | zero => rfl
    | succ d =>
      have h' : myMul a (succ d) = zero := Eq.trans (Eq.symm h) (myMulZero a)
      cases my_mul_eq_zero a (succ d) h' with
      | inl h1 => exact False.elim (ha h1)
      | inr h2 => exact False.elim (mySuccNeqZero d h2)
  | succ n ih =>
    cases c with
    | zero =>
      have h' : myMul a (succ n) = zero := Eq.trans h (myMulZero a)
      cases my_mul_eq_zero a (succ n) h' with
      | inl h1 => exact False.elim (ha h1)
      | inr h2 => exact False.elim (mySuccNeqZero n h2)
    | succ d =>
      have h' : myMul a n = myMul a d :=
        my_add_right_cancel (myMul a n) (myMul a d) a
          (Eq.trans (Eq.symm (myMulSucc a n)) (Eq.trans h (myMulSucc a d)))
      exact congrArg succ (ih d h')

theorem my_mul_right_eq_self (a b : ℕ) (ha : a ≠ zero) (h : myMul a b = a) : b = succ zero := by
  exact my_mul_left_cancel a b zero.succ (fun a => ha a) (Eq.mpr (congrArg (fun y => myMul a b = y) (myMulOne a)) h)
  -- solve_by_sat only [my_mul_left_cancel, myMulOne] works straight away!

--Powers

def myPow : ℕ → ℕ → ℕ
| y,   zero => succ zero
| y, succ x => myMul (myPow y x) y

@[solve_by_sat]
theorem myPowZero a : myPow a zero = succ zero := by rfl --solve_by_sat didn't get this. (But the proof is just rfl?)
@[solve_by_sat]
theorem myPowSucc a b : myPow a (succ b) = myMul (myPow a b) a := by rfl --solve_by_sat didn't get this. (But the proof is just rfl?)

@[solve_by_sat]
theorem my_zero_pow_zero : myPow (zero : ℕ) zero = succ zero := by exact myPowZero zero --Solve_by_sat works straight away.

@[solve_by_sat]
theorem my_zero_pow_succ (m : ℕ) : myPow (zero : ℕ) (succ m) = zero := by
  exact Eq.trans (myPowSucc zero m) (myMulZero (myPow zero m))
  --Solve_by_sat works straight away.

theorem my_pow_one (a : ℕ) : myPow a (succ zero) = a := by
  --solve_by_sat fails
  --solve_by_sat [mySuccMul, myZeroMul] fails
  rw [myPowSucc, myPowZero, mySuccMul, myZeroMul, myZeroAdd]

theorem my_one_pow (m : ℕ) : myPow (succ zero : ℕ) m = succ zero := by
  --solve_by_sat fails
  induction m with
  | zero      => exact myPowZero zero.succ --solve_by_sat works straight away.
  | succ n ih => --solve_by_sat failed
                --solve_by_sat [myPowSucc] failed (even thought it's only two rewrites)
                 rw [myPowSucc, ih]
                 --solve_by_sat [myPow.eq_1, myPow.eq_2] failed here
                 rfl
                 --The proof is actually five rewrites, the final rfl hide three of them (mySuccMul, myZeroMul, myZeroAdd)

theorem my_pow_two (a : ℕ) : myPow a (succ (succ zero)) = myMul a a := by
  --solve_by_sat fails, but the proof is just rfl.
  rfl

theorem my_pow_add (a m n : ℕ) : myPow a (myAdd m n) = myMul (myPow a m) (myPow a n) := by
  induction n with
  | zero      => exact Eq.mpr (congrArg (fun y => myPow a (myAdd m zero) = y) (Eq.trans (congrArg (fun y => myMul (myPow a m) y) (myPowZero a)) (myMulOne (myPow a m)))) (congrArg (fun y => myPow a y) (myAddZero m))
                 --solve_by_sat [myAddZero, myPowZero, myMulOne] works!
  | succ n ih => rw [myAddSucc, myPowSucc, ih, myPowSucc, myMulAssoc]
                 --solve_by_sat [myAddSucc, myPowSucc, myMulAssoc] fails

theorem my_mul_pow (a b n : ℕ) : myPow (myMul a b) n = myMul (myPow a n) (myPow b n) := by
  induction n with
  | zero      => rw [myPowZero, myPowZero, myPowZero]; rfl
                 --solve_by_sat fails (myPowZero is tagged.)
  | succ n ih => rw [myPowSucc, myPowSucc, myPowSucc, ih]
                 --solve_by_sat [myMulComm, myMulAssoc] fails here
                 grind [myMulComm, myMulAssoc]

theorem my_pow_pow (a m n : ℕ) : myPow (myPow a m) n = myPow a (myMul m n) := by
  induction n with
  | zero      => exact Eq.mpr (congrArg (fun y => myPow (myPow a m) zero = y) (Eq.trans (congrArg (fun y => myPow a y) (myMulZero m)) (myPowZero a))) (myPowZero (myPow a m))
                 --solve_by_sat works!
  | succ n ih => rw [myPowSucc, ih, ←my_pow_add, myMulSucc]
                 --solve_by_sat [myPowSucc, myMulSucc, my_pow_add] fails

theorem my_add_sq (a b : ℕ) : myPow (myAdd a b) (succ (succ zero)) =
  myAdd (myPow a (succ (succ zero))) (myAdd (myPow b (succ (succ zero))) (myMul (succ (succ zero)) (myMul a b))) := by
  rw [myPowSucc, myPowSucc, myPowZero, myOneMul, myDistrib, myRightDistrib, myRightDistrib]
  rw [myPowSucc, myPowSucc, myPowZero, myPowSucc, myPowSucc, myPowZero, myOneMul, myOneMul]
  rw [mySuccMul, mySuccMul, myZeroMul, myZeroAdd]
  rw [myMulComm b a]
  -- solve_by_sat [myAddAssoc, myAddComm] fails
  grind [myAddAssoc, myAddComm]
