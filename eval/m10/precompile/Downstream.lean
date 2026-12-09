/-
10a-2 step 6 (M10_PLAN 7.1): a downstream project's file. The package is required (as a local path, and as the git
branch `m10`); this file is the project's library root, built by `lake build`.
- Three quick-start goals (SPEC 2.3): a chain of lemmas, implications, a case analysis.
- Whether the tactic runs compiled: the `SolveBySat` shared libraries mapped in the process, and the time of one
  call: `a = b ∨ a < b ∨ b < a` with `byCases` at N = 7, its least proof (10.5M clauses; the encoding takes 5.2 s compiled,
  and interpreted at least 155 s, its time at N = 6; MEASURE.md).
-/
import SolveBySat

set_option solve_by_sat.suggest false

-- chains of lemmas (5 nodes)
theorem qs_chain (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat [Nat.le_trans]

-- implications (3 nodes)
theorem qs_imp (A B C : Prop) : (A → B) → (B → C) → A → C := by
  solve_by_sat []

-- case analysis on a hypothesis (`cases`, on by default)
theorem qs_cases (A B : Prop) : A ∨ B → B ∨ A := by
  solve_by_sat []

#print axioms qs_chain
#print axioms qs_imp
#print axioms qs_cases

open Lean in
#eval show IO Unit from do
  let maps ← IO.FS.readFile "/proc/self/maps"
  let libs := (maps.splitOn "\n").filterMap fun l =>
    let p := (l.splitOn " ").getLast!
    if (p.splitOn "SolveBySat_").length > 1 then some (System.FilePath.mk p).fileName.get! else none
  IO.println s!"SolveBySat shared libraries mapped: {libs.eraseDups}"

set_option solve_by_sat.feedback true in
set_option solve_by_sat.timeout 0 in
set_option maxHeartbeats 0 in
theorem qs_timing (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  solve_by_sat [Nat.lt_or_lt_of_ne] (nodes := 7) (byCases := true)
