/-
Milestone 10, stage 10a (M10_PLAN 2.4): cancellation.

When Lean cancels the elaboration (the language server sets the command's cancellation token when the file is edited),
the call stops within about a second and kills the SAT solver. These tests set the token themselves (`Core.Context
.cancelTk?`), as the server does, and check that the call ends with Lean's interrupt, soon after the token is set, and
that no solver process is left (`/proc/<pid>` is gone).

1. `runSolverWith` on a CNF that takes the solver well over a second: the pigeonhole CNF with 11 pigeons and 10 holes
   (CaDiCaL 2.1.2 needs about 36 s on the test machine; NOTES.md, "10a"), the token set after 1 s.
2. A tactic call whose solver is running (the test solver `Test/m10_slow_solver.py` never answers a CNF of more than
   1000 clauses), the token set 0.3 s after the solver started.
3. A tactic call cancelled while it encodes (with a time limit, the encoding runs as a task the call stops waiting
   for), the token set after 1 s: no solver was started.

The time bounds (1 s after the token) are wide against the 50 ms polling, so that no result depends on the machine.

Run: `SOLVE_BY_SAT_SOLVER=Test/m10_slow_solver.py SOLVE_BY_SAT_SLOW_ABOVE=1000 lake env lean Test/M10Cancel.lean`
— success means no errors.
-/
import SolveBySat
import Test.Pin
import Test.M10Util

-- The milestone 9 options at their defaults (M9_PLAN 6.14) and the milestone 10 options, each set explicitly
-- (`Test/Pin.lean`): the time limit is explicit, so that no result depends on the machine's speed.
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
pin_option solve_by_sat.timeout 300
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest false

open Lean Meta Elab SolveBySat SolveBySat.M10

#eval show IO Unit from do
  unless ← slowSolverSet do
    throw <| IO.userError "run this file with SOLVE_BY_SAT_SOLVER=Test/m10_slow_solver.py SOLVE_BY_SAT_SLOW_ABOVE=1000"

/-! ### 1. The solver on a hard CNF (the test solver passes it to CaDiCaL: 561 clauses) -/

/-- info: PHP(10): cancelled; the call ended within 1 s of the token; no solver left -/
#guard_msgs in
#eval show MetaM Unit from do
  let F := phpCNF 10
  unless F.clauses.size ≤ 1000 do throwError "the CNF must go to CaDiCaL"
  let tk ← IO.CancelToken.new
  let setAt ← IO.mkRef 0
  let _ ← IO.asTask do
    IO.sleep 1000
    setAt.set (← IO.monoMsNow)
    tk.set
  let r ← runSolverWith F none (some tk)
  let t1 ← IO.monoMsNow
  let pid ← lastSolverPid.get
  unless r matches .cancelled do throwError "PHP(10): the solver answered before the token was set"
  unless t1 - (← setAt.get) ≤ 1000 do throwError "PHP(10): the call ended {t1 - (← setAt.get)} ms after the token"
  if ← pidAlive pid then throwError "PHP(10): the solver {pid} is still running"
  logInfo "PHP(10): cancelled; the call ended within 1 s of the token; no solver left"

/-! ### 2, 3. The tactic -/

/-- Elaborate `by tac` against `ty` with a cancellation token set after `delay` ms (counted from the start of a new
solver when `afterSolver`); the call must end with Lean's interrupt within 1 s of the token. -/
def cancelled (ty : Lean.Term) (tac : TSyntax `tactic) (afterSolver : Bool) (delay : Nat) : Term.TermElabM String := do
  let ty ← Term.elabType ty
  let mv ← mkFreshExprMVar ty
  let tk ← IO.CancelToken.new
  let pid0 ← lastSolverPid.get
  let setAt ← IO.mkRef 0
  let _ ← IO.asTask do
    if afterSolver then
      for _ in [0:600] do
        if (← lastSolverPid.get) != pid0 then break
        IO.sleep 50
    IO.sleep delay.toUInt32
    setAt.set (← IO.monoMsNow)
    tk.set
  let r ← catchAllT <| withTheReader Core.Context (fun c => { c with cancelTk? := some tk }) do
    Term.runTactic mv.mvarId! (← `(Lean.Parser.Term.byTactic| by $tac:tactic)) .term
  let t1 ← IO.monoMsNow
  let pid ← lastSolverPid.get
  let started := pid != pid0
  match r with
  | .ok _ => throwError "the call ended without being cancelled"
  | .error e => unless e.isInterrupt do throwError "the call failed otherwise: {e.toMessageData}"
  unless t1 - (← setAt.get) ≤ 1000 do throwError "the call ended {t1 - (← setAt.get)} ms after the token"
  if started && (← pidAlive pid) then throwError "the solver {pid} is still running"
  return s!"interrupted within 1 s of the token; {if started then "the solver was started and is gone" else "no solver was started"}"

-- 2: N = 5 has 4.2k clauses: the test solver never answers
/-- info: solver running: interrupted within 1 s of the token; the solver was started and is gone -/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  let s ← cancelled (← `(∀ (P Q R : Prop), P → Q → R → P ∧ Q ∧ R)) (← `(tactic| (intros; solve_by_sat [] (nodes := 5))))
    true 300
  logInfo m!"solver running: {s}"

-- 3: with byCases and byContra, N = 6 (1.6M clauses) takes the encoder far more than the 0.1 s before the token, compiled
-- (about 1.2 s, the library precompiled since 10a-2) and interpreted (about a minute). (10a had N = 5 and the token after
-- 1 s, which held only interpreted: compiled, N = 5 is encoded in about 0.5 s; NOTES.md, "10a-2: precompiling".)
/-- info: encoding: interrupted within 1 s of the token; no solver was started -/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  let s ← cancelled (← `(∀ (p q r : Prop), p ∧ (q ∨ r) → (p ∧ q) ∨ (p ∧ r)))
    (← `(tactic| set_option solve_by_sat.byCases true in set_option solve_by_sat.byContra true in solve_by_sat [] (nodes := 6))) false 100
  logInfo m!"encoding: {s}"
