/-
10a-2 step 3 (M10_PLAN 7.1): does the tactic run compiled here? Two signs:
- the shared libraries of `SolveBySat` mapped in this process (`/proc/self/maps`);
- the time of one encoding: `a = b ∨ a < b ∨ b < a` with `byCases` at N = 3 (504k clauses) took 12.9 s interpreted
  and 0.2 s compiled in 10a; the summary gives the N = 3 step's time (encoding and solving, about 1.3 s of solving).
-/
import SolveBySat

open Lean in
#eval show IO Unit from do
  let maps ← IO.FS.readFile "/proc/self/maps"
  let libs := (maps.splitOn "\n").filterMap fun l =>
    let p := (l.splitOn " ").getLast!
    if (p.splitOn "SolveBySat_").length > 1 then some (System.FilePath.mk p).fileName.get! else none
  let libs := libs.eraseDups
  IO.println s!"SolveBySat shared libraries mapped: {libs.length} {libs}"

set_option solve_by_sat.feedback true in
set_option solve_by_sat.suggest false in
set_option solve_by_sat.timeout 0 in
set_option maxHeartbeats 0 in
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  solve_by_sat [Nat.lt_or_lt_of_ne] (nodes := 3) (byCases := true)
