/-
Milestone 10, 10d-fix (M10_PLAN 7.5, decisions 3.2, 3.3, 3.6): nothing a call starts outlives it.

The goal is the owner's (TESTING.md, finding 2): `myAdd x y = myAdd y x` from `myZeroAdd`, `mySuccAdd`, `myAddZero`, with
phase 2's options (`rewriteMiddle`, `induction`) at N = 14, whose encoding takes several seconds compiled. Each test
measures against the same encoding's full time, taken in the same file (`fullEncodeMs`).

1. **Cancellation during a long encoding**: the token is set 1 s after the encoding starts; the call must end (with
   Lean's interrupt) within 1 s of the token, and no encoding may be running when it returns.
2. **The time limit reached during an encoding** (`(timeout := 1)`): the call must end within 1 s of its deadline, with
   the time limit message, and no encoding running.
3. **`solve_by_sat!`**: phase 1 stops at its time limit while it encodes; phase 2 must start with no encoding running
   (`phaseStartEncodings` is `#[0, 0]`).
4. **The other stages** (decision 3.3): the token set before the call stops it while it compiles; a token set while the
   pinned call is checked (its encoding at N = 12) stops the call within 1 s. (The stages' times on this machine: compiling
   2 to 3 ms, decoding 0.09 to 0.35 s at N = 12 to 20, the `exact` re-elaboration 3 to 6 ms; NOTES.md, 10d-fix.)
5. **Mutation checks**: each safeguard removed by `solve_by_sat.stopMutant` makes its test fail: `encoder` (the
   encoder never checks) fails 1 and 2, `wait` (the call neither stops nor waits for the encoding: the state before
   10d-fix) fails 3. The compiler, the decoder and the `exact` re-elaboration need no check of their own: their loops
   reach Lean's (`whnf`, `isDefEq` and the elaborator call `Core.checkSystem`). A first version added checks there
   with a mutant that skipped them; test 4a still stopped in the compiler without them, so they were taken out
   (NOTES.md, 10d-fix).
6. **The same CNF**: the stoppable encoder, with a check that never stops, gives the pure encoder's DIMACS text byte for
   byte (three option sets); a check that stops at once gives no encoding.

The time bounds (1 s after the token or the deadline) are wide against the checks (every 4,096 clauses), so that no
result depends on the machine; each test also requires the full encoding to take at least 2 s, so that a late stop
would show.

Run: `lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so Test/M10Stop.lean` (compiled; interpreted, the
encodings are about 50 times longer and the bounds still hold) — success means no errors.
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
pin_option solve_by_sat.timeout 300
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest false

set_option maxHeartbeats 0

namespace M10Stop

inductive myNat where
| zero : myNat
| succ : myNat → myNat

open myNat

def myAdd : myNat → myNat → myNat
| zero,   y => y
| succ x, y => succ (myAdd x y)

theorem myZeroAdd (x : myNat) : myAdd zero x = x := rfl
theorem mySuccAdd (x y : myNat) : myAdd (succ x) y = succ (myAdd x y) := rfl
theorem myAddZero (x : myNat) : myAdd x zero = x := by
  induction x with
  | zero => rfl
  | succ n ih => exact (mySuccAdd n zero).trans (congrArg succ ih)

open Lean Meta Elab Tactic SolveBySat SolveBySat.M10

/-- The goal of the tests. -/
def commType : MetaM Expr := do
  withLocalDeclD `x (mkConst ``myNat) fun x => withLocalDeclD `y (mkConst ``myNat) fun y => do
    mkForallFVars #[x, y] (← mkEq (← mkAppM ``myAdd #[x, y]) (← mkAppM ``myAdd #[y, x]))

/-- Phase 2's options. -/
def phase2 (o : Options) : Options :=
  ((o.setBool `solve_by_sat.rewriteMiddle true).setBool `solve_by_sat.induction true).setBool
    `solve_by_sat.inductionProofFields true

/-- The time of the full encoding (and DIMACS text) of the goal at `N` with phase 2's options, as the call makes it. -/
def fullEncodeMs (N : Nat) : MetaM Nat := do
  let o := phase2 (← getOptions)
  let C ← withOptions (fun _ => o) <| compile (← commType) #[``myZeroAdd, ``mySuccAdd, ``myAddZero] (compileOptionsOf o)
  let t0 ← IO.monoMsNow
  let .ok _ ← encodeTask C.forest N (encodeOptionsOf o) none none | throwError "the full encoding was stopped"
  return (← IO.monoMsNow) - t0

/-- Wait until no encoding runs (after a mutation check left one running), at most 60 s. -/
def drain : IO Unit := do
  for _ in [0:6000] do
    if (← encodingsRunning.get) == 0 then return
    IO.sleep 10

/-- Run `tac` on the goal with a cancellation token set `delay` ms after the call enters `stage` (`""`: at once, before
the call). The result (`ok`, `interrupt`, or the error's first line), the time from the token to the end (ms), the
encodings running at the end, and the stages entered. -/
def runWithToken (tac : TSyntax `tactic) (stage : String) (delay : Nat) (mutant := "") :
    Term.TermElabM (String × Nat × Nat × Array String) := do
  drain
  stageLog.set #[]
  let ty ← commType
  let mv ← mkFreshExprMVar ty
  let tk ← IO.CancelToken.new
  let setAt ← IO.mkRef 0
  if stage == "" then
    setAt.set (← IO.monoMsNow); tk.set
  else
    let _ ← IO.asTask do
      for _ in [0:60000] do
        if (← stageLog.get).any (·.1 == stage) then break
        IO.sleep 5
      IO.sleep delay.toUInt32
      setAt.set (← IO.monoMsNow)
      tk.set
  let r ← catchAllT <| withTheReader Core.Context (fun c => { c with cancelTk? := some tk }) <|
    withOptions (fun o => solve_by_sat.stopMutant.set o mutant) do
      Term.withoutErrToSorry <| Term.runTactic mv.mvarId! (← `(Lean.Parser.Term.byTactic| by $tac:tactic)) .term
  let t1 ← IO.monoMsNow
  let running ← encodingsRunning.get
  let res ← match r with
    | .ok _ => pure "ok"
    | .error e => if e.isInterrupt then pure "interrupt" else
        return (((← e.toMessageData.toString).splitOn "\n").head!, 0, running, (← stageLog.get).map (·.1))
  let set ← setAt.get
  return (res, if set == 0 then 0 else t1 - set, running, (← stageLog.get).map (·.1))

/-- Test 1: cancellation 1 s into the N = 14 encoding. -/
def cancelDuringEncoding (full : Nat) (mutant := "") : Term.TermElabM String := do
  let (res, late, running, _) ← runWithToken (← `(tactic| set_option solve_by_sat.rewriteMiddle true in set_option solve_by_sat.induction true in solve_by_sat [myZeroAdd, mySuccAdd, myAddZero] (nodes := 14))) "encoding" 1000 mutant
  unless full ≥ 2000 do throwError "the full encoding takes {full} ms: too short for the test"
  if res != "interrupt" then return s!"FAIL: the call ended with {res}"
  if late > 1000 then return s!"FAIL: the call ended {late} ms after the token (the full encoding: {full} ms)"
  if running != 0 then return s!"FAIL: {running} encodings still running"
  return "ok: interrupted within 1 s of the token, no encoding running"

/-- Test 2: the time limit (1 s) reached during the N = 14 encoding. -/
def limitDuringEncoding (full : Nat) (mutant := "") : Term.TermElabM String := do
  drain
  let ty ← commType
  let mv ← mkFreshExprMVar ty
  let t0 ← IO.monoMsNow
  let tac ← `(tactic| set_option solve_by_sat.rewriteMiddle true in set_option solve_by_sat.induction true in solve_by_sat [myZeroAdd, mySuccAdd, myAddZero] (nodes := 14) (timeout := 1))
  let r ← catchAllT <| withOptions (fun o => solve_by_sat.stopMutant.set o mutant) do
    Term.withoutErrToSorry <| Term.runTactic mv.mvarId! (← `(Lean.Parser.Term.byTactic| by $tac:tactic)) .term
  let t1 ← IO.monoMsNow
  let running ← encodingsRunning.get
  unless full ≥ 2000 do throwError "the full encoding takes {full} ms: too short for the test"
  let msg ← match r with
    | .ok _ => return "FAIL: a proof"
    | .error e => e.toMessageData.toString
  unless (msg.splitOn "stopped at N = 14 after").length > 1 do return s!"FAIL: {msg}"
  if t1 - t0 > 2000 then return s!"FAIL: the call ended {t1 - t0 - 1000} ms after its deadline (the full encoding: {full} ms)"
  if running != 0 then return s!"FAIL: {running} encodings still running"
  return "ok: the time limit message within 1 s of the deadline, no encoding running"

/-- Test 3: `solve_by_sat!`, each phase stopped at its 1 s limit while encoding at N = 14. -/
def bangPhases (mutant := "") : Term.TermElabM String := do
  drain
  phaseStartEncodings.set #[]
  let ty ← commType
  let mv ← mkFreshExprMVar ty
  let tac ← `(tactic| solve_by_sat! [myZeroAdd, mySuccAdd, myAddZero] (nodes := 14) (timeout := 1))
  let r ← catchAllT <| withOptions (fun o => solve_by_sat.stopMutant.set o mutant) do
    Term.withoutErrToSorry <| Term.runTactic mv.mvarId! (← `(Lean.Parser.Term.byTactic| by $tac:tactic)) .term
  let ps ← phaseStartEncodings.get
  let msg ← match r with
    | .ok _ => return "FAIL: a proof"
    | .error e => e.toMessageData.toString
  unless (msg.splitOn "no proof in either phase").length > 1 do return s!"FAIL: {msg}"
  if ps != #[0, 0] then return s!"FAIL: encodings running at the start of each phase: {ps}"
  return s!"ok: encodings running at the start of each phase: {ps}"

/-- Test 4a: the token set before the phase starts (`runPhase`, as the call runs it): the compiler stops at its first
check, before it returns. -/
def tokenBefore : MetaM String := do
  let goal ← commType
  let P : Progress := { lines := ← IO.mkRef #[] }
  stageLog.set #[]
  let tk ← IO.CancelToken.new
  tk.set
  let t0 ← IO.monoMsNow
  let r ← catchAll <| withTheReader Core.Context (fun c => { c with cancelTk? := some tk }) <|
    runPhase goal #[``myZeroAdd, ``mySuccAdd, ``myAddZero] (some 4) P t0
  let stages := (← stageLog.get).map (·.1)
  match r with
  | .ok _ => return s!"FAIL: the phase ended without being cancelled (stages {stages})"
  | .error e => unless e.isInterrupt do return s!"FAIL: {← e.toMessageData.toString}"
  if stages != #["compiling"] then return s!"FAIL: the stages entered: {stages}"
  return s!"ok: interrupted in the stages {stages}"

/-- Test 4b: the token set 0.3 s into the pinned call's check (its encoding at N = 12). The call proves the induction
case `myAdd (succ n) zero = succ n` from `ih` with `mySuccAdd`; `myZeroAdd` is unused, so the pinned call is checked. -/
def cancelDuringPinned (mutant := "") : Term.TermElabM String := do
  drain
  stageLog.set #[]
  let ty ← withLocalDeclD `n (mkConst ``myNat) fun n => do
    let ih ← mkEq (← mkAppM ``myAdd #[n, mkConst ``myNat.zero]) n
    let goal ← mkEq (← mkAppM ``myAdd #[← mkAppM ``myNat.succ #[n], mkConst ``myNat.zero]) (← mkAppM ``myNat.succ #[n])
    mkForallFVars #[n] (← mkArrow ih goal)
  let mv ← mkFreshExprMVar ty
  let tk ← IO.CancelToken.new
  let setAt ← IO.mkRef 0
  let _ ← IO.asTask do
    for _ in [0:60000] do
      if (← stageLog.get).any (·.1 == "pinned") then break
      IO.sleep 5
    IO.sleep 300
    setAt.set (← IO.monoMsNow)
    tk.set
  let tac ← `(tactic| (intro n ih; solve_by_sat [mySuccAdd, myZeroAdd] (nodes := 12)))
  let r ← catchAllT <| withTheReader Core.Context (fun c => { c with cancelTk? := some tk }) <|
    withOptions (fun o => solve_by_sat.suggest.set (solve_by_sat.stopMutant.set o mutant) true) do
      Term.withoutErrToSorry <| Term.runTactic mv.mvarId! (← `(Lean.Parser.Term.byTactic| by $tac:tactic)) .term
  let t1 ← IO.monoMsNow
  let stages := (← stageLog.get).map (·.1)
  unless stages.contains "pinned" do return s!"FAIL: the pinned call was not checked (stages {stages})"
  match r with
  | .ok _ => return s!"FAIL: the call ended without being cancelled (stages {stages})"
  | .error e => unless e.isInterrupt do return s!"FAIL: {← e.toMessageData.toString}"
  let late := t1 - (← setAt.get)
  if late > 1000 then return s!"FAIL: the call ended {late} ms after the token"
  if (← encodingsRunning.get) != 0 then return "FAIL: an encoding still running"
  return "ok: interrupted within 1 s of the token, during the pinned call's check"

/-! ### The tests -/

/-- info: full encoding at N = 14: at least 2 s -/
#guard_msgs in
#eval show MetaM Unit from do
  let ms ← fullEncodeMs 14
  unless ms ≥ 2000 do throwError "the full encoding takes {ms} ms: too short for the tests"
  logInfo "full encoding at N = 14: at least 2 s"

/-- info: 1. ok: interrupted within 1 s of the token, no encoding running -/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  logInfo m!"1. {← cancelDuringEncoding (← fullEncodeMs 14)}"

/-- info: 2. ok: the time limit message within 1 s of the deadline, no encoding running -/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  logInfo m!"2. {← limitDuringEncoding (← fullEncodeMs 14)}"

/-- info: 3. ok: encodings running at the start of each phase: #[0, 0] -/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  logInfo m!"3. {← bangPhases}"

/-- info: 4a. ok: interrupted in the stages #[compiling] -/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  logInfo m!"4a. {← tokenBefore}"

/-- info: 4b. ok: interrupted within 1 s of the token, during the pinned call's check -/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  logInfo m!"4b. {← cancelDuringPinned}"

/-! ### 6. The stoppable encoder makes the same CNF

The stoppable encoder (`encodeStop`, and `toDimacsT` in `StopIO`, as the call runs them) with a check that never stops
gives the DIMACS text of the pure `encode` and `toDimacs`, byte for byte, on the goal with phase 1's and phase 2's
options (N = 1 to 8) and with `byCases` and `byContra` (N = 1 to 6); a check that stops at once gives no encoding. -/

/-- The DIMACS texts of both encoders at each N; the first N where they differ, if any. -/
def sameText (o : Options) (maxN : Nat) : MetaM String := do
  let C ← withOptions (fun _ => o) <| compile (← commType) #[``myZeroAdd, ``mySuccAdd, ``myAddZero] (compileOptionsOf o)
  let enc := encodeOptionsOf o
  for N in [1:maxN+1] do
    let E := encode C.forest N enc
    let some E' ← (encodeStop C.forest N enc (pure false) : BaseIO _) | return s!"FAIL: stopped at N = {N}"
    let some d' ← (StopIO.run' E'.cnf.toDimacsT (pure false) : BaseIO _) | return s!"FAIL: text stopped at N = {N}"
    unless E.cnf.toDimacs == d' do return s!"FAIL: the texts differ at N = {N}"
    unless E.info.earlyExit == E'.info.earlyExit do return s!"FAIL: the early exits differ at N = {N}"
  if (← (encodeStop C.forest maxN enc (pure true) : BaseIO _)).isSome then
    return "FAIL: a check that stops gave an encoding"
  return s!"ok: the same text at N = 1 to {maxN}"

/--
info: 6. phase 1: ok: the same text at N = 1 to 8
---
info: 6. phase 2: ok: the same text at N = 1 to 8
---
info: 6. byCases, byContra: ok: the same text at N = 1 to 6
-/
#guard_msgs in
#eval show MetaM Unit from do
  let o ← getOptions
  logInfo m!"6. phase 1: {← sameText o 8}"
  logInfo m!"6. phase 2: {← sameText (phase2 o) 8}"
  logInfo m!"6. byCases, byContra: {← sameText ((o.setBool `solve_by_sat.byCases true).setBool `solve_by_sat.byContra true) 6}"

/-! ### Mutation checks: each test fails with its safeguard removed -/

/-- Each mutant's test must fail (its result starts with `FAIL`). -/
def mustFail (what : String) (r : String) : MetaM Unit := do
  unless r.startsWith "FAIL" do throwError "{what}: the mutant was not caught ({r})"
  logInfo m!"{what}: caught"

/--
info: encoder, test 1: caught
---
info: encoder, test 2: caught
---
info: wait, test 3: caught
-/
#guard_msgs in
#eval show Term.TermElabM Unit from do
  let full ← fullEncodeMs 14
  mustFail "encoder, test 1" (← cancelDuringEncoding full "encoder")
  mustFail "encoder, test 2" (← limitDuringEncoding full "encoder")
  mustFail "wait, test 3" (← bangPhases "wait")
  drain

end M10Stop
