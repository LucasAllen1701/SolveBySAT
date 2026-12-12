/-
Milestone 10, 10d-fix (M10_PLAN 7.5): the items found before the owner's testing, the solver's own time limit, and a
call that uses a theorem whose proof is still being elaborated.

1. **The list is optional** (decision 1): `solve_by_sat` and `solve_by_sat!` without `[…]` mean the empty list, bare
   and with an option after them; the pinned call in "Try this" still prints the list, even when it is empty.
2. **The solver's own time limit** (decision 3.4): with a deadline, CaDiCaL is started with `-t S`, S the whole seconds
   left rounded up, plus 2; without a deadline (`(timeout := 0)`), or for another solver, no `-t`. The mutation check
   `solve_by_sat.stopMutant = "solverLimit"` (no `-t`) makes the first test fail. (A solver's `c UNKNOWN` answer is the
   time limit: `Test/M10Unknown.lean`, run with a fake solver.)
3. **A constant of H whose proof is still being elaborated** (decision 3.3; NOTES.md, 10d-fix step 2.1): the compiler
   reads its type without waiting for its proof (`getConstVal`), so the call does not spend its time limit waiting. The
   theorem `slowP` takes 4 s to prove (`sleep_ms`); the call that uses it has a 2 s limit and must prove its goal.

Run: `lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so Test/M10dFix.lean` — success means no errors.
-/
import SolveBySat
import Test.Pin
import Test.M10Util

pin_option solve_by_sat.iffEq true
pin_option solve_by_sat.rewrite true
pin_option solve_by_sat.eqTrans true
pin_option solve_by_sat.rewriteTrim true
pin_option solve_by_sat.rewriteLiberal false
pin_option solve_by_sat.rewriteMiddle false
pin_option solve_by_sat.cases true
pin_option solve_by_sat.induction false
pin_option solve_by_sat.inductionProofFields false
pin_option solve_by_sat.inductionUsing ""
pin_option solve_by_sat.byCases false
pin_option solve_by_sat.byContra false
pin_option solve_by_sat.maxNodes 10
pin_option solve_by_sat.timeout 30
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest true

namespace M10dFix

open Lean Meta Elab Tactic SolveBySat SolveBySat.M10

/-! ### 1. The list is optional -/

/--
info: Try these:
  [apply] solve_by_sat [] (nodes := 3)
  [apply] exact h₂ (h₁ p)
-/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat

/--
info: Try these:
  [apply] solve_by_sat [] (nodes := 3)
  [apply] exact h₂ (h₁ p)
-/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat (maxNodes := 4)

/--
info: Try these:
  [apply] solve_by_sat [] (nodes := 3)
  [apply] exact h₂ (h₁ p)
solve_by_sat!: the proof was found in phase 1 (the call as given)
-/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat!

/--
info: Try these:
  [apply] solve_by_sat [] (nodes := 3) (induction := true) (inductionProofFields := true)
  [apply] exact fun b => Bool.casesOn b hf ht
solve_by_sat!: the proof was found in phase 2 (with rewriteMiddle, induction and its proof fields)
-/
#guard_msgs in
example (P : Bool → Prop) (hf : P false) (ht : P true) : ∀ b : Bool, P b := by
  solve_by_sat! (maxNodes := 4)

-- the empty list written out is the same call
/--
info: Try these:
  [apply] solve_by_sat [] (nodes := 3)
  [apply] exact h₂ (h₁ p)
-/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  solve_by_sat [] (maxNodes := 4)

/-! ### 2. The solver's own time limit -/

/-- The solver's command line of a call of `tac` on `ty` with the options `o`, without the file. -/
def solverArgs (ty : Lean.Term) (tac : TSyntax `tactic) (o : Options → Options := id) : Term.TermElabM (Array String) := do
  lastSolverArgs.set #[]
  let ty ← Term.elabType ty
  let mv ← mkFreshExprMVar ty
  withOptions (fun x => o (solve_by_sat.suggest.set x false)) do
    Term.withoutErrToSorry <| Term.runTactic mv.mvarId! (← `(Lean.Parser.Term.byTactic| by $tac:tactic)) .term
  let a ← lastSolverArgs.get
  return (a.extract 1 (a.size - 1)).push (System.FilePath.mk (a[0]?.getD "")).fileName.get!

/-- The arguments must be `-q -t S cadical` with `lo ≤ S ≤ hi`. -/
def checkLimit (a : Array String) (lo hi : Nat) : MetaM String := do
  match a.toList with
  | ["-q", "-t", s, "cadical"] =>
    let some k := s.toNat? | return s!"FAIL: {a}"
    if lo ≤ k && k ≤ hi then return s!"ok: -q -t S cadical, {lo} ≤ S ≤ {hi}" else return s!"FAIL: {a}"
  | _ => return s!"FAIL: {a}"

/-- info: timeout 30: ok: -q -t S cadical, 31 ≤ S ≤ 32 -/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  let a ← solverArgs (← `(∀ (P Q : Prop), P → (P → Q) → Q)) (← `(tactic| (intros; solve_by_sat [] (nodes := 2))))
  logInfo m!"timeout 30: {← checkLimit a 31 32}"

/-- info: timeout 0: [-q, cadical] -/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  let a ← solverArgs (← `(∀ (P Q : Prop), P → (P → Q) → Q))
    (← `(tactic| (intros; solve_by_sat [] (nodes := 2) (timeout := 0))))
  logInfo m!"timeout 0: {a}"

-- another solver gets no `-t` (here the test solver, which never answers: the deadline kills it after 1 s)
/-- info: another solver: timeout; #[m10_slow_solver.py] -/
#guard_msgs in
#eval show IO Unit from do
  lastSolverArgs.set #[]
  let r ← runSolverWith (phpCNF 3) (some ((← IO.monoMsNow) + 1000)) none (some "Test/m10_slow_solver.py")
  let a ← lastSolverArgs.get
  let kind := match r with | .timeout => "timeout" | .cancelled => "cancelled" | .sat _ => "sat" | .unsat => "unsat"
  IO.println s!"another solver: {kind}; {(a.extract 1 (a.size - 1)).push (System.FilePath.mk a[0]!).fileName.get!}"

-- the mutation check: without `-t`, the first test fails
/-- info: mutant solverLimit: caught ([-q, cadical]) -/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  let a ← solverArgs (← `(∀ (P Q : Prop), P → (P → Q) → Q)) (← `(tactic| (intros; solve_by_sat [] (nodes := 2))))
    (solve_by_sat.stopMutant.set · "solverLimit")
  let r ← checkLimit a 31 32
  unless r.startsWith "FAIL" do throwError "mutant solverLimit: not caught ({r})"
  logInfo m!"mutant solverLimit: caught ({a})"

/-! ### 3. A constant of H whose proof is still being elaborated -/

/-- `sleep_ms k`: sleep for `k` ms (a slow proof). -/
elab "sleep_ms " k:num : tactic => do IO.sleep k.getNat.toUInt32

/-- A proposition only `slowP` proves (the tactic does not unfold it). -/
def SlowP : Prop := True

theorem slowP : SlowP := by
  sleep_ms 4000
  trivial

/--
info: Try these:
  [apply] solve_by_sat [M10dFix.slowP] (nodes := 1)
  [apply] exact slowP
-/
#guard_msgs in
theorem usesSlowP : SlowP := by
  solve_by_sat [slowP] (timeout := 2)

end M10dFix
