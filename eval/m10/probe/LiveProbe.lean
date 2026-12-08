import Lean
open Lean Elab Tactic Language

/-- `live_probe k ms`: k progress lines, one every `ms` milliseconds, each published as a snapshot while the
tactic is still running; then a final `logInfo`. Without `tacSnap?` the lines go to stderr. -/
syntax (name := liveProbe) "live_probe " num num : tactic

def stamp : IO String := return s!"{(← IO.monoMsNow)}"

@[tactic liveProbe, incremental] def evalLiveProbe : Tactic := fun stx => do
  let k := stx[1].toNat
  let ms := stx[2].toNat
  let ref ← getRef
  let fileName ← getFileName
  let pos := (← getFileMap).toPosition (ref.getPos?.getD 0)
  let mkDiag (s : String) : BaseIO Snapshot.Diagnostics :=
    Snapshot.Diagnostics.ofMessageLog (MessageLog.empty.add
      { fileName, pos, severity := .information, data := s })
  match (← readThe Term.Context).tacSnap? with
  | none =>
    for i in [0:k] do
      IO.eprintln s!"live_probe (stderr) line {i} at {← stamp}"
      IO.sleep ms.toUInt32
  | some snap =>
    -- the tactic's own node: no inner, its `finished` is the head of a chain of promises
    let first ← IO.Promise.new (α := Snapshot.Diagnostics)
    let p0 ← IO.Promise.new (α := SnapshotTree)
    let t0 : SnapshotTask SnapshotTree := { stx? := none, reportingRange := .skip, cancelTk? := none, task := p0.resultD default }
    let fin : Lean.Elab.Tactic.TacticFinishedSnapshot := { diagnostics := .empty, moreSnaps := #[t0], state? := none }
    let ft : SnapshotTask Lean.Elab.Tactic.TacticFinishedSnapshot := { stx? := none, reportingRange := .skip, cancelTk? := none, task := .pure fin }
    let inner : Lean.Elab.Tactic.TacticParsedSnapshotInner Lean.Elab.Tactic.TacticParsedSnapshot :=
      { desc := "live_probe", diagnostics := .empty, stx := ref, finished := ft, inner? := none }
    snap.new.resolve { transformed := { raw := inner }, next := #[] }
    let _ := first
    let mut cur := p0
    for i in [0:k] do
      let nxt ← IO.Promise.new (α := SnapshotTree)
      let tn : SnapshotTask SnapshotTree := { reportingRange := .skip, cancelTk? := none, task := nxt.resultD default, stx? := none }
      cur.resolve (.mk { diagnostics := ← mkDiag s!"live_probe line {i} at {← stamp}" } #[tn])
      cur := nxt
      IO.sleep ms.toUInt32
    cur.resolve (.mk { diagnostics := .empty } #[])
  logInfo m!"live_probe done at {← stamp}"

/-- `cancel_probe path`: wait in steps of 50 ms, checking the elaboration's cancellation token; on
cancellation append "cancelled at T" to `path` and stop. Runs at most 60 s. -/
syntax (name := cancelProbe) "cancel_probe " str : tactic

@[tactic cancelProbe] def evalCancelProbe : Tactic := fun stx => do
  let path := stx[1].isStrLit?.get!
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn s!"started at {← stamp}, token {(← readThe Core.Context).cancelTk?.isSome}"
  h.flush
  -- a child process, killed by the token's callback
  let child ← IO.Process.spawn { cmd := "sleep", args := #["300"] }
  h.putStrLn s!"child pid {child.pid}"; h.flush
  if let some tk := (← readThe Core.Context).cancelTk? then
    tk.onSet do
      let _ ← (do child.kill; h.putStrLn s!"onSet: killed child at {← stamp}"; h.flush : IO Unit).toBaseIO
  for _ in [0:1200] do
    if let some tk := (← readThe Core.Context).cancelTk? then
      if ← tk.isSet then
        h.putStrLn s!"cancelled (token) at {← stamp}"; h.flush
        let _ ← child.tryWait
        Core.checkInterrupted
    IO.sleep 50
  h.putStrLn s!"ran to the end at {← stamp}"; h.flush
