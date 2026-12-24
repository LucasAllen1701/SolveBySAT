/-
Milestone 10 (M10_PLAN 2.9): helpers for the Lean tests of 10a.

- `#norm_msgs in cmd`: elaborates `cmd` and gives its messages with every time (`12.34 s`) replaced by `_ s`, so that
  `#guard_msgs` can check a summary (M10_PLAN 2.3) whose times depend on the machine.
- `#stderr_msgs in cmd`: elaborates `cmd` and adds what it wrote on the standard error stream as one message (the
  feedback lines of a call without a snapshot, M10_PLAN 2.3).
- `snap_lines tac`: runs the tactic `tac` with an incremental snapshot of its own, as the language server gives one, and
  reports the lines the tactic published in it while it ran (M10_PLAN 2.3).
- `catchAll`: runs a `MetaM` action and returns its exception, interrupts included (which `try … catch` rethrows).
- `phpCNF n`: the pigeonhole CNF, n + 1 pigeons in n holes (UNSAT, and hard for resolution).
-/
import Lean
import SolveBySat

namespace SolveBySat.M10

open Lean Meta Elab Command Tactic

/-- Replace each `d.dd s` (a time) by `_ s`. -/
def normTimes (s : String) : String := Id.run do
  let cs := s.toList.toArray
  let mut out := ""
  let mut i := 0
  while i < cs.size do
    -- a run of digits, a point, two digits, a space and `s`
    if cs[i]!.isDigit && (i == 0 || !cs[i - 1]!.isDigit) then
      let mut j := i
      while j < cs.size && cs[j]!.isDigit do j := j + 1
      if j + 4 < cs.size + 1 && cs[j]? == some '.' && (cs[j + 1]?.map Char.isDigit) == some true &&
          (cs[j + 2]?.map Char.isDigit) == some true && cs[j + 3]? == some ' ' && cs[j + 4]? == some 's' &&
          (cs[j + 5]?.map Char.isAlpha) != some true then
        out := out ++ "_ s"
        i := j + 5
        continue
    out := out.push cs[i]!
    i := i + 1
  return out

/-- `#norm_msgs in cmd`: the messages of `cmd`, with times replaced by `_ s`. -/
syntax (name := normMsgs) "#norm_msgs " "in" ppLine command : command

@[command_elab normMsgs] def elabNormMsgs : CommandElab := fun stx => do
  let before ← modifyGet fun st => (st.messages, { st with messages := {} })
  elabCommand stx[2]
  let msgs := (← get).messages
  let mut out := before
  for m in msgs.toList do
    out := out.add { m with data := normTimes (← m.data.toString) }
  modify fun st => { st with messages := out }

/-- `#stderr_msgs in cmd`: the messages of `cmd`, then what it wrote on the standard error stream. -/
syntax (name := stderrMsgs) "#stderr_msgs " "in" ppLine command : command

@[command_elab stderrMsgs] def elabStderrMsgs : CommandElab := fun stx => do
  let (err, ()) ← IO.FS.withIsolatedStreams (isolateStderr := true) (elabCommand stx[2])
  logInfoAt stx s!"stderr:\n{normTimes err}"

/-- The lines of a snapshot tree, in order. -/
partial def treeLines (t : Language.SnapshotTree) : BaseIO (Array String) := do
  let mut out := #[]
  for m in t.element.diagnostics.msgLog.toList do
    out := out.push (← m.data.toString)
  for c in t.children do
    if ← IO.hasFinished c.task then out := out ++ (← treeLines c.task.get)
    else out := out.push "(a snapshot task not resolved)"
  return out

/-- `snap_lines tac`: run `tac` with an incremental snapshot, then report the lines published in it. -/
syntax (name := snapLines) "snap_lines " tactic : tactic

@[tactic snapLines] def evalSnapLines : Tactic := fun stx => do
  let p ← IO.Promise.new
  let report : TacticM Unit := do
    unless ← IO.hasFinished p.result? do
      logInfo "snapshot lines: the snapshot was not resolved"
      return
    let snap : Tactic.TacticParsedSnapshot := p.result?.get.getD default
    let lines ← treeLines (Language.toSnapshotTree snap)
    logInfo m!"snapshot lines:\n{"\n".intercalate (lines.toList.map normTimes)}"
  try
    withTheReader Term.Context (fun ctx => { ctx with tacSnap? := some { old? := none, new := p } }) do
      evalTactic stx[1]
  finally
    report

/-- Run `x`, returning its exception (interrupts included) instead of throwing it. -/
def catchAll (x : MetaM α) : MetaM (Except Exception α) := fun mctx ms cctx cs =>
  (x mctx ms cctx cs).toBaseIO

/-- The pigeonhole CNF: n + 1 pigeons, n holes. -/
def phpCNF (n : Nat) : CNF := Id.run do
  let v := fun (p h : Nat) => p * n + h + 1
  let mut cls : Array (Array Int) := #[]
  for p in [0:n + 1] do
    cls := cls.push ((List.range n).toArray.map fun h => (v p h : Int))
  for h in [0:n] do
    for p in [0:n + 1] do
      for q in [p + 1:n + 1] do
        cls := cls.push #[-(v p h : Int), -(v q h : Int)]
  return { nVars := (n + 1) * n, clauses := cls }

/-- Whether process `pid` exists. -/
def pidAlive (pid : UInt32) : IO Bool := System.FilePath.pathExists s!"/proc/{pid}"

end SolveBySat.M10

namespace SolveBySat.M10
open Lean Elab

/-- `catchAll` for `TermElabM`. -/
def catchAllT (x : Term.TermElabM α) : Term.TermElabM (Except Exception α) := fun c s => catchAll (x c s)

/-- Whether this process runs with the test solver of `Test/m10_slow_solver.py`. -/
def slowSolverSet : IO Bool := do
  return ((← IO.getEnv "SOLVE_BY_SAT_SOLVER").getD "").endsWith "m10_slow_solver.py"

end SolveBySat.M10

namespace SolveBySat.M10

/-- The tally of `#reelab` (`Test/M10TryThis.lean`). -/
structure Tally where
  goals : Nat := 0
  proved : Nat := 0
  pinnedOk : Nat := 0
  exactOffered : Nat := 0
  exactOk : Nat := 0
  failures : Array String := #[]
  settings : Array (String × Nat) := #[]
  leftOut : Array String := #[]
  deriving Inhabited

initialize tally : IO.Ref Tally ← IO.mkRef {}

end SolveBySat.M10
