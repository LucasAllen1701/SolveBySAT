/-
Milestone 10, 10d-fix-3 (M10_PLAN 7.7): the SAT solver is started without a fork.

`SolveBySat/c/spawn.c` starts the solver with `posix_spawn` (Linux, macOS); `IO.Process.spawn` (a fork) stays where
`posix_spawn` is missing, and the testing-only `solve_by_sat.spawnMutant = "fork"` uses it everywhere (the mutation
check). `solverStarts` records how each solver was started.

1. `posix_spawn` is available here, and starts the solver: in `runSolverWith`, and in a tactic call (every N of the
   search); with `spawnMutant` (or `fork := true`) the record says `IO.Process.spawn`, and the check of 1 fails on it.
2. Both ways give the same answers and the same exit statuses: SAT, UNSAT, an exit status, a signal (128 + the signal),
   standard output and standard error kept apart, standard input empty.
3. Cancellation and the deadline kill the solver and reap it, both ways: its `/proc/<pid>` is gone (a zombie keeps it),
   and no `cadical` child of this process is left.
4. A solver that cannot be started (missing, or not executable) gives 10d-fix-2's message at the stage `starting the
   SAT solver`, both ways.

Run: `lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so Test/M10Spawn.lean` (in `run_all.sh`), with the
toolchain's CaDiCaL (`SOLVE_BY_SAT_SOLVER` unset) — success means no errors.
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
pin_option solve_by_sat.timeout 60
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest false

open Lean Meta Elab Tactic SolveBySat SolveBySat.M10

#eval show IO Unit from do
  if let some s ← IO.getEnv "SOLVE_BY_SAT_SOLVER" then
    unless s.isEmpty do throw <| IO.userError "run this file with the toolchain's CaDiCaL (SOLVE_BY_SAT_SOLVER unset)"

/-! ### 1. The solver is started by `posix_spawn` -/

/-- info: posix_spawn available: true -/
#guard_msgs in
#eval IO.println s!"posix_spawn available: {spawnAvailable ()}"

/-- The starts recorded while `x` runs. -/
def startsOf (x : IO α) : IO (α × Array String) := do
  solverStarts.set #[]
  let a ← x
  return (a, ← solverStarts.get)

/-- The check of 1: every start recorded was by `posix_spawn`, and there was at least one. -/
def allSpawn (l : Array String) : Bool := !l.isEmpty && l.all (· == "posix_spawn")

/-- info: runSolverWith: unsat, started by #[posix_spawn]; with fork := true: unsat, started by #[IO.Process.spawn] -/
#guard_msgs in
#eval show IO Unit from do
  let show' : SolveOutcome → String
    | .sat _ => "sat" | .unsat => "unsat" | .timeout => "timeout" | .cancelled => "cancelled"
  let (r, l) ← startsOf (runSolverWith (phpCNF 4) none none)
  let (r', l') ← startsOf (runSolverWith (phpCNF 4) none none (fork := true))
  unless allSpawn l do throw <| IO.userError s!"FAIL: started by {l}"
  IO.println s!"runSolverWith: {show' r}, started by {l}; with fork := true: {show' r'}, started by {l'}"

/-- `solve_by_sat`'s starts, checked by 1's check; `logInfo` says what was recorded. -/
elab "check_starts " t:tactic : tactic => do
  solverStarts.set #[]
  evalTactic t
  let l ← solverStarts.get
  logInfo m!"started by {l}; every start by posix_spawn: {allSpawn l}"

-- the N search starts a solver at N = 1, 2 and 3
/-- info: started by [posix_spawn, posix_spawn, posix_spawn]; every start by posix_spawn: true -/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  check_starts solve_by_sat

-- with a fixed N, and in `solve_by_sat!`
/-- info: started by [posix_spawn]; every start by posix_spawn: true -/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  check_starts solve_by_sat (nodes := 3)

/--
info: solve_by_sat!: the proof was found in phase 1 (the call as given)
---
info: started by [posix_spawn, posix_spawn, posix_spawn]; every start by posix_spawn: true
-/
#guard_msgs in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  check_starts solve_by_sat!

-- the mutation check: with `spawnMutant = "fork"` every start is by `IO.Process.spawn`, and the check fails
/--
info: started by [IO.Process.spawn, IO.Process.spawn, IO.Process.spawn]; every start by posix_spawn: false
-/
#guard_msgs in
set_option solve_by_sat.spawnMutant "fork" in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  check_starts solve_by_sat

/-- info: started by [IO.Process.spawn]; every start by posix_spawn: false -/
#guard_msgs in
set_option solve_by_sat.spawnMutant "fork" in
example (P Q R : Prop) (h₁ : P → Q) (h₂ : Q → R) (p : P) : R := by
  check_starts solve_by_sat (nodes := 3)

/-! ### 2. The same answers and exit statuses both ways -/

/-- Run `cmd args` both ways to its end: its exit status, its standard output and its standard error. -/
def runBoth (cmd : String) (args : Array String) : IO (Array (UInt32 × String × String)) := do
  let mut res := #[]
  for fork in [false, true] do
    let c ← if fork then startFork cmd args else startSpawn cmd args
    try
      let mut code := none
      while code.isNone do
        code ← c.tryWait
        IO.sleep 5
      let (out, err) ← c.output
      res := res.push (code.getD 0, (← IO.ofExcept out), err)
    finally
      c.cleanup
  return res

/--
info: exit 3: same both ways: true (3, "out\n", "err\n")
signal 9: same both ways: true (137, "", "")
stdin empty: same both ways: true (0, "0\n", "")
-/
#guard_msgs in
#eval show IO Unit from do
  for (name, args) in [("exit 3", #["-c", "echo out; echo err >&2; exit 3"]), ("signal 9", #["-c", "kill -9 $$"]),
                       ("stdin empty", #["-c", "wc -c"])] do
    let r ← runBoth "sh" args
    let (code, out, err) := r[0]!
    IO.println s!"{name}: same both ways: {r[0]! == r[1]!} ({code}, {repr (out.trimAsciiStart.toString)}, {repr err})"

/-- info: PHP(4): unsat both ways; a satisfiable CNF: the same model both ways: true -/
#guard_msgs in
#eval show IO Unit from do
  let a ← runSolverWith (phpCNF 4) none none
  let b ← runSolverWith (phpCNF 4) none none (fork := true)
  -- a satisfiable CNF with one model (1 false, 2 and 3 true)
  let F : CNF := { nVars := 3, clauses := #[#[1, 2], #[-1], #[-2, 3]] }
  let sat ← runSolverWith F none none
  let sat' ← runSolverWith F none none (fork := true)
  let same := match sat, sat' with
    | .sat m, .sat m' => m == m' && m == #[false, false, true, true]
    | _, _ => false
  unless (a matches .unsat) && (b matches .unsat) do throw <| IO.userError "FAIL: PHP(4)"
  IO.println s!"PHP(4): unsat both ways; a satisfiable CNF: the same model both ways: {same}"

/-! ### 3. Cancellation and the deadline kill the solver and reap it, both ways -/

/-- The `cadical` processes whose parent is this process. -/
def cadicalChildren : IO (Array String) := do
  let me ← IO.Process.getPID
  let mut res := #[]
  for e in ← System.FilePath.readDir "/proc" do
    unless e.fileName.all Char.isDigit do continue
    let stat ← try IO.FS.readFile (e.path / "stat") catch _ => continue
    -- `pid (comm) state ppid …`
    let parts := stat.splitOn ") "
    let comm := ((parts[0]!.splitOn " (")[1]?).getD ""
    let rest := (parts.getLast!).splitOn " "
    if comm == "cadical" && rest[1]? == some (toString me) then res := res.push e.fileName
  return res

/--
info: posix_spawn, cancelled: cancelled; reaped: true; no cadical child left: true
posix_spawn, deadline: timeout; reaped: true; no cadical child left: true
IO.Process.spawn, cancelled: cancelled; reaped: true; no cadical child left: true
IO.Process.spawn, deadline: timeout; reaped: true; no cadical child left: true
-/
#guard_msgs in
#eval show IO Unit from do
  -- PHP(11): CaDiCaL needs far more than the 0.5 s before the token or the deadline
  let F := phpCNF 11
  for fork in [false, true] do
    for how in ["cancelled", "deadline"] do
      let tk ← IO.CancelToken.new
      let _ ← IO.asTask do
        IO.sleep 500
        if how == "cancelled" then tk.set
      let now ← IO.monoMsNow
      let deadline? := if how == "deadline" then some (now + 500) else none
      let r ← runSolverWith F deadline? (some tk) (fork := fork)
      let pid ← lastSolverPid.get
      let r := match r with
        | .sat _ => "sat" | .unsat => "unsat" | .timeout => "timeout" | .cancelled => "cancelled"
      IO.println s!"{if fork then "IO.Process.spawn" else "posix_spawn"}, {how}: {r}; reaped: {!(← pidAlive pid)}; \
        no cadical child left: {(← cadicalChildren).isEmpty}"

/-! ### 4. A solver that cannot be started: 10d-fix-2's message, both ways -/

/--
info: posix_spawn, missing: starting the SAT solver: could not execute external process '/nonexistent/cadical'
posix_spawn, not executable: starting the SAT solver: could not execute external process 'Test/M10Spawn.lean'
IO.Process.spawn, missing: starting the SAT solver: could not execute external process '/nonexistent/cadical'
IO.Process.spawn, not executable: starting the SAT solver: could not execute external process 'Test/M10Spawn.lean'
-/
#guard_msgs in
#eval show IO Unit from do
  for fork in [false, true] do
    for (how, path) in [("missing", "/nonexistent/cadical"), ("not executable", "Test/M10Spawn.lean")] do
      match ← runSolverStaged (phpCNF 3) none none (some path) (fork := fork) with
      | .error (stage, msg) =>
        IO.println s!"{if fork then "IO.Process.spawn" else "posix_spawn"}, {how}: {stage}: {msg}"
      | .ok _ => IO.println "FAIL: an answer"
