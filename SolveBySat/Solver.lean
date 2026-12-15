/-
SolveBySat.Solver: locate a SAT solver, run it on a CNF, parse and verify the model.

Solver lookup order:
1. the environment variable `SOLVE_BY_SAT_SOLVER` (any DIMACS solver printing `s`/`v` lines);
2. `cadical` next to the running executable — this is how `bv_decide` finds the CaDiCaL
   bundled with the toolchain (`Lean/Meta/Tactic/BVDecide/TacticContext.lean`), and it
   applies when the tactic runs inside `lean`;
3. `<sysroot>/bin/cadical` via `Lean.findSysroot`, which covers compiled test executables;
4. `cadical` on `PATH`.
-/
import SolveBySat.CNF
import Lean.Util.Path

namespace SolveBySat

inductive SatResult where
  /-- `model[v]` is the value of variable `v` (index 0 unused). -/
  | sat (model : Array Bool)
  | unsat
  deriving Inhabited

def SatResult.isSat : SatResult → Bool
  | .sat _ => true
  | .unsat => false

def findSolver : IO String := do
  if let some s ← IO.getEnv "SOLVE_BY_SAT_SOLVER" then
    if !s.isEmpty then return s
  let exe := System.FilePath.exeExtension
  if let some dir := (← IO.appPath).parent then
    let p := (dir / "cadical").withExtension exe
    if ← p.pathExists then return p.toString
  try
    let p := (← Lean.findSysroot) / "bin" / ("cadical" : System.FilePath).withExtension exe
    if ← p.pathExists then return p.toString
  catch _ => pure ()
  return "cadical"

/-- Parse solver output in the SAT competition format. -/
def parseSolverOutput (nVars : Nat) (out : String) : Except String SatResult := do
  let mut status : Option Bool := none
  let mut model := Array.replicate (nVars + 1) false
  for line in out.splitOn "\n" do
    let line := line.trimAscii.toString
    if line.startsWith "s " then
      if line == "s SATISFIABLE" then status := some true
      else if line == "s UNSATISFIABLE" then status := some false
      else throw s!"unexpected solver status line: {line}"
    else if line.startsWith "v" then
      for tok in ((line.drop 1).toString.replace "\t" " ").splitOn " " do
        if tok.isEmpty then continue
        let some x := tok.toInt? | throw s!"bad model token: {tok}"
        if x == 0 then continue
        let v := x.natAbs
        if v > nVars then throw s!"model mentions variable {v} > {nVars}"
        model := model.set! v (x > 0)
  match status with
  | some true => return .sat model
  | some false => return .unsat
  | none => throw "solver printed no status line"

/-- Write `F` as DIMACS, run the solver, and parse the result. A returned model is
checked against every clause; a model that violates a clause is an error. -/
def runSolver (F : CNF) (solver? : Option String := none) : IO SatResult := do
  let solver ← match solver? with
    | some s => pure s
    | none => findSolver
  let (h, path) ← IO.FS.createTempFile
  try
    h.putStr F.toDimacs
    h.flush
    let quiet := if (System.FilePath.mk solver).fileStem == some "cadical" then #["-q"] else #[]
    let out ← IO.Process.output { cmd := solver, args := quiet.push path.toString }
    -- CaDiCaL exits with 10 (SAT) / 20 (UNSAT); anything else is a failure.
    unless out.exitCode == 10 || out.exitCode == 20 do
      throw <| IO.userError s!"SAT solver '{solver}' exited with code {out.exitCode}:\n{out.stderr}"
    match parseSolverOutput F.nVars out.stdout with
    | .error e => throw <| IO.userError s!"SAT solver '{solver}': {e}"
    | .ok r =>
      if let .sat m := r then
        unless F.satisfiedBy m do
          throw <| IO.userError s!"SAT solver '{solver}' returned a model that violates the CNF"
      return r
  finally
    IO.FS.removeFile path

/-! ## Milestone 10 (M10_PLAN 2.2, 2.4): a solver run with a deadline and cancellation

`runSolver` above blocks until the solver exits. `runSolverWith` starts the solver as a child process (since 10d-fix-3
with `posix_spawn`, its output in temporary files; see below), and polls the child every 1 to 50 ms.
At the deadline, or when the cancellation token is set, or when the calling task is cancelled (`IO.checkCanceled`),
it kills the solver (SIGTERM, then SIGKILL after 1 s) and waits for it, so that no solver process is left behind.
The CNF is the same, and so is the answer when the solver finishes. -/

/-- The outcome of `runSolverWith`. -/
inductive SolveOutcome where
  | sat (model : Array Bool)
  | unsat
  /-- The deadline passed before the solver answered; the solver was killed. -/
  | timeout
  /-- The cancellation token was set (or the task cancelled); the solver was killed. -/
  | cancelled
  deriving Inhabited

/-- The process id of the last solver `runSolverWith` started (for the cancellation test). -/
initialize lastSolverPid : IO.Ref UInt32 ← IO.mkRef 0

/-- The command line of the last solver `runSolverWith` started (for the tests): the solver, then its arguments, the
file last. -/
initialize lastSolverArgs : IO.Ref (Array String) ← IO.mkRef #[]

/-! ### 10d-fix-3 (M10_PLAN 7.7): the solver started without a fork

Lean 4.36's `IO.Process.spawn` forks; with `vm.overcommit_memory = 0` Linux refuses the fork once the Lean process has
reserved more than memory and swap together (finding 3). `SolveBySat/c/spawn.c` (compiled by Lake with the toolchain's
`clang`, `lakefile.lean`) starts the solver with `posix_spawn`, which does not copy the parent. Where `posix_spawn` is not
available (Windows; the C file decides when it is compiled), `spawnAvailable ()` is false and the solver is started with
`IO.Process.spawn` as before. -/

/-- Whether `SolveBySat/c/spawn.c` was compiled with `posix_spawn` (Linux, macOS). -/
@[extern "solve_by_sat_spawn_available"] opaque spawnAvailable : Unit → Bool

/-- Start `cmd` with `args` by `posix_spawnp` (looked up on `PATH`), standard input from /dev/null, standard output and
standard error written to the files `out` and `err`; the child's pid. -/
@[extern "solve_by_sat_spawn"] opaque spawnRaw (cmd : @& String) (args : @& Array String) (out err : @& String) :
  IO UInt32

/-- `waitpid` without blocking: `none` while the child runs, else its exit status (128 + the signal when a signal ended
it, as `IO.Process.Child.wait`). -/
@[extern "solve_by_sat_try_wait"] opaque tryWaitRaw (pid : UInt32) : IO (Option UInt32)

/-- Send the signal `sig` to the process `pid`. -/
@[extern "solve_by_sat_kill"] opaque killRaw (pid : UInt32) (sig : UInt32) : IO Unit

/-- How each solver run by `runSolverCore` was started, in order (for the tests; at most 10,000 entries are kept):
`posix_spawn`, or `IO.Process.spawn` (where `posix_spawn` is missing, or with `fork := true`, testing only:
`solve_by_sat.spawnMutant = "fork"`). -/
initialize solverStarts : IO.Ref (Array String) ← IO.mkRef #[]

/-- Record how a solver was started. -/
def recordStart (how : String) : BaseIO Unit :=
  solverStarts.modify fun l => (if l.size ≥ 10000 then l.extract 5000 l.size else l).push how

/-- A running solver, started either way: what `runSolverCore` needs of it. -/
structure SolverChild where
  pid : UInt32
  /-- `none` while it runs, else its exit status. -/
  tryWait : IO (Option UInt32)
  /-- SIGTERM. -/
  term : IO Unit
  /-- SIGKILL. -/
  kill : IO Unit
  /-- After it has exited: its standard output and standard error (the error stream's read errors give ""). -/
  output : IO (Except IO.Error String × String)
  /-- Remove what the start made (the output files of `posix_spawn`). -/
  cleanup : IO Unit

/-- Start the solver with `posix_spawn`, its output in two temporary files read after it exits. -/
def startSpawn (solver : String) (args : Array String) : IO SolverChild := do
  let (_, outPath) ← IO.FS.createTempFile
  let (_, errPath) ← IO.FS.createTempFile
  let rm : IO Unit := do
    try IO.FS.removeFile outPath catch _ => pure ()
    try IO.FS.removeFile errPath catch _ => pure ()
  let pid ← try spawnRaw solver args outPath.toString errPath.toString catch e => rm; throw e
  recordStart "posix_spawn"
  return { pid
           tryWait := tryWaitRaw pid
           term := killRaw pid 15
           kill := killRaw pid 9
           output := do
             let out ← (IO.FS.readFile outPath).toBaseIO
             let err ← match ← (IO.FS.readFile errPath).toBaseIO with
               | .ok s => pure s
               | .error _ => pure ""
             return (out, err)
           cleanup := rm }

/-- Start the solver with `IO.Process.spawn` (a fork), its output read on two dedicated threads (so that a large model
cannot fill the pipe). -/
def startFork (solver : String) (args : Array String) : IO SolverChild := do
  let child ← IO.Process.spawn { cmd := solver, args, stdin := .null, stdout := .piped, stderr := .piped }
  recordStart "IO.Process.spawn"
  let outT ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let errT ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
  return { pid := child.pid
           tryWait := child.tryWait
           term := child.kill
           kill := do
             let _ ← IO.Process.output { cmd := "kill", args := #["-KILL", toString child.pid] }
           output := do
             let out ← IO.wait outT
             let err ← match ← IO.wait errT with
               | .ok s => pure s
               | .error _ => pure ""
             return (out, err)
           cleanup := pure () }

/-- Kill `c` (SIGTERM; SIGKILL if it has not exited after 1 s) and reap it. -/
def SolverChild.killAndReap (c : SolverChild) : IO Unit := do
  try c.term catch _ => pure ()
  for _ in [0:100] do
    if (← c.tryWait).isSome then return
    IO.sleep 10
  try c.kill catch _ => pure ()
  repeat
    if (← c.tryWait).isSome then return
    IO.sleep 1

/-- Run the solver on `F` until it answers, the monotonic clock passes `deadline?` (ms, `IO.monoMsNow`), or
`cancelTk?` is set. A returned model is checked against every clause, as in `runSolver`. `dimacs?`: `F.toDimacs`, when
the caller has it already; otherwise the text is written here, and its writing stops at the deadline or on
cancellation too (10d-fix).

10d-fix (M10_PLAN 7.5, decision 3.4): with a deadline, CaDiCaL (a solver whose file name is `cadical`) is also given
its own time limit, `-t S` with S the whole seconds left, rounded up, plus 2, so that it stops by itself if Lean's
server dies while it runs. Other solvers get no `-t`. An exit with status 0 and `c UNKNOWN` in the output (CaDiCaL
2.1.2 at its `-t` limit) is the time limit. `timeLimit := false` (testing only, `solve_by_sat.stopMutant =
"solverLimit"`) leaves `-t` out.

10d-fix-3 (M10_PLAN 7.7): the solver is started with `posix_spawn` where it is available (`startSpawn`), else with
`IO.Process.spawn` (`startFork`); `fork := true` (testing only, `solve_by_sat.spawnMutant = "fork"`) uses
`IO.Process.spawn` everywhere. Its arguments, its input file, its answer, its exit status and the kill are the same
either way. -/
def runSolverCore (stage : IO.Ref String) (F : CNF) (deadline? : Option Nat := none)
    (cancelTk? : Option IO.CancelToken := none) (solver? : Option String := none) (dimacs? : Option String := none)
    (timeLimit : Bool := true) (inject : String := "") (fork : Bool := false) : IO SolveOutcome := do
  stage.set "writing the SAT problem"
  let solver ← match solver? with
    | some s => pure s
    | none => findSolver
  let late : IO Bool := match deadline? with
    | some d => return (← IO.monoMsNow) ≥ d
    | none => pure false
  let dimacs ← match dimacs? with
    | some d => pure d
    | none =>
      let chk : BaseIO Bool := do
        if ← IO.checkCanceled then return true
        if let some tk := cancelTk? then
          if ← tk.isSet then return true
        late.catchExceptions fun _ => pure false
      match ← StopIO.run' F.toDimacsT chk with
      | some d => pure d
      | none => return (if ← late then .timeout else .cancelled)
  if inject == "write" then throw <| IO.userError "injected error (testing only: solve_by_sat.solveErrorMutant)"
  let (h, path) ← IO.FS.createTempFile
  try
    h.putStr dimacs
    h.flush
    let isCadical := (System.FilePath.mk solver).fileStem == some "cadical"
    let quiet := if isCadical then #["-q"] else #[]
    let now ← IO.monoMsNow
    let limit : Array String := match deadline? with
      | some d =>
        if isCadical && timeLimit then
          #["-t", toString ((d - min d now + 999) / 1000 + 2)]
        else #[]
      | none => #[]
    let args := quiet ++ limit |>.push path.toString
    lastSolverArgs.set (#[solver] ++ args)
    stage.set "starting the SAT solver"
    if inject == "start" then throw <| IO.userError "injected error (testing only: solve_by_sat.solveErrorMutant)"
    let child ← if !fork && spawnAvailable () then startSpawn solver args else startFork solver args
    try
      lastSolverPid.set child.pid
      stage.set "reading the SAT solver's answer"
      let mut wait := 1
      let mut stop : Option SolveOutcome := none
      let mut code : UInt32 := 0
      repeat
        if let some c ← child.tryWait then
          code := c
          break
        let cancelled ← match cancelTk? with
          | some tk => tk.isSet
          | none => pure false
        if cancelled || (← IO.checkCanceled) then
          stop := some .cancelled
          break
        if let some d := deadline? then
          if (← IO.monoMsNow) ≥ d then
            stop := some .timeout
            break
        IO.sleep wait.toUInt32
        wait := min 50 (2 * wait)
      if let some o := stop then
        child.killAndReap
        let _ ← child.output
        return o
      let (out, err) ← child.output
      let out ← IO.ofExcept out
      if inject == "read" then throw <| IO.userError "injected error (testing only: solve_by_sat.solveErrorMutant)"
      -- 10d-fix: CaDiCaL 2.1.2 at its own `-t` limit prints `c UNKNOWN` and exits 0: the time limit
      if code == 0 && (out.splitOn "c UNKNOWN").length > 1 then
        return .timeout
      -- 10d-fix-2: Lean 4.36 starts a process with `fork` and `execvp`; when `execvp` fails, the child prints this and
      -- exits with status 255: the solver could not be started
      if code == 255 && err.startsWith "could not execute external process" then
        stage.set "starting the SAT solver"
        throw <| IO.userError err.trimAscii.toString
      -- CaDiCaL exits with 10 (SAT) / 20 (UNSAT); anything else is a failure.
      unless code == 10 || code == 20 do
        throw <| IO.userError s!"SAT solver '{solver}' exited with code {code}:\n{err}"
      match parseSolverOutput F.nVars out with
      | .error e => throw <| IO.userError s!"SAT solver '{solver}': {e}"
      | .ok r =>
        match r with
        | .sat m =>
          unless F.satisfiedBy m do
            throw <| IO.userError s!"SAT solver '{solver}' returned a model that violates the CNF"
          return .sat m
        | .unsat => return .unsat
    finally
      child.cleanup
  finally
    IO.FS.removeFile path

/-- `runSolverCore`, whose errors propagate as they are. -/
def runSolverWith (F : CNF) (deadline? : Option Nat := none) (cancelTk? : Option IO.CancelToken := none)
    (solver? : Option String := none) (dimacs? : Option String := none) (timeLimit : Bool := true)
    (fork : Bool := false) : IO SolveOutcome := do
  runSolverCore (← IO.mkRef "") F deadline? cancelTk? solver? dimacs? timeLimit (fork := fork)

/-- 10d-fix-2 (M10_PLAN 7.6.4, decision 1.2): `runSolverWith`, with an error while solving returned with the stage it
happened in: `writing the SAT problem` (the temporary file), `starting the SAT solver` (the process), or `reading the
SAT solver's answer` (its exit, its output, the check of its model). `inject` (testing only,
`solve_by_sat.solveErrorMutant`): an error at the stage `write`, `start` or `read`. -/
def runSolverStaged (F : CNF) (deadline? : Option Nat := none) (cancelTk? : Option IO.CancelToken := none)
    (solver? : Option String := none) (dimacs? : Option String := none) (timeLimit : Bool := true)
    (inject : String := "") (fork : Bool := false) : IO (Except (String × String) SolveOutcome) := do
  let stage ← IO.mkRef ""
  try
    return .ok (← runSolverCore stage F deadline? cancelTk? solver? dimacs? timeLimit inject fork)
  catch e =>
    return .error (← stage.get, toString e)

end SolveBySat
