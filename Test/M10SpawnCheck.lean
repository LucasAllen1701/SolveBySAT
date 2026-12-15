/-
Milestone 10, 10d-fix-3 step 5 (M10_PLAN 7.7): the recorded check of finding 3.

`m10_spawncheck SIZES MODE`: reserve private writable mappings of SIZES GiB (comma-separated, each smaller than the
machine's memory, never touched: `eval/m10/fix3/reserve.c`), so that the process's accountable memory exceeds memory and
swap together, as the editor's worker did on the owner's computer; then start CaDiCaL through the tactic's own code
(`runSolverStaged`, as `solve_by_sat` calls it) on two small CNFs, with MODE `spawn` (`posix_spawn`, the tactic's path
since 10d-fix-3) or `fork` (`IO.Process.spawn`, `fork := true`: testing only, as `solve_by_sat.spawnMutant = "fork"`).
The solver's path is found before the memory is reserved (`findSolver` may start `lean` to find the toolchain).

Driver: `eval/m10/fix3/spawncheck.py` (output `eval/m10/fix3/spawncheck_ocN.txt`).
-/
import SolveBySat
import Test.M10Util

open SolveBySat

@[extern "m10_reserve"] opaque reserve (gib : UInt32) : UInt32

def status (keys : List String) : IO String := do
  let t ← IO.FS.readFile "/proc/self/status"
  return " ".intercalate <| (t.splitOn "\n").filter (fun l => keys.any (l.startsWith ·)) |>.map
    fun l => (l.splitOn "\t").filter (· ≠ "") |> " ".intercalate |>.replace " kB" "" |>.replace ": " ":" |>.replace "  " "" |>.replace ": " ":" |>.trimAscii.toString

def describe : Except (String × String) SolveOutcome → String
  | .ok (.sat m) => s!"SAT, model {m.toList.drop 1}"
  | .ok .unsat => "UNSAT"
  | .ok .timeout => "time limit"
  | .ok .cancelled => "cancelled"
  | .error (stage, msg) => s!"ERROR while {stage}: {msg}"

def main (args : List String) : IO UInt32 := do
  let [sizes, mode] := args | IO.eprintln "usage: m10_spawncheck SIZES(GiB, comma-separated) spawn|fork"; return 2
  let fork := mode == "fork"
  let solver ← findSolver
  let gibs := (sizes.splitOn ",").filterMap String.toNat? |>.filter (· > 0)
  for g in gibs do
    let e := reserve g.toUInt32
    if e != 0 then
      IO.println s!"reserve {g} GiB: mmap failed (errno {e})"
      return 1
  IO.println s!"mode {mode}: reserved {gibs} GiB (never touched); {← status ["VmSize", "VmData", "VmRSS"]} kB"
  solverStarts.set #[]
  -- PHP(3): 4 pigeons, 3 holes (UNSAT); and a satisfiable CNF with one model (1 false, 2 and 3 true)
  let r1 ← runSolverStaged (SolveBySat.M10.phpCNF 3) none none (some solver) (fork := fork)
  let r2 ← runSolverStaged { nVars := 3, clauses := #[#[1, 2], #[-1], #[-2, 3]] } none none (some solver) (fork := fork)
  IO.println s!"  PHP(3): {describe r1}"
  IO.println s!"  a satisfiable CNF: {describe r2}"
  IO.println s!"  started by {← solverStarts.get} (solver {solver})"
  return 0
