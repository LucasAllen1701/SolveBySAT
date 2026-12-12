-- 10d-fix step 5: is a finished call's result shown while a declaration above it is still elaborated?
import SolveBySat

elab "sleep_ms " k:num : tactic => do IO.sleep k.getNat.toUInt32

theorem slow : True := by
  sleep_ms 20000
  trivial

-- the exact term is left out (pp.proofs false prints `⋯`)
set_option pp.proofs false in
theorem a1 (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat []

-- the exact term is offered
theorem a2 (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat []

-- a plain error, no solve_by_sat
theorem a3 : False := by
  trivial
