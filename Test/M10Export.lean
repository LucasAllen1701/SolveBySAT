/-
Milestone 10, 10d-fix-2 (M10_PLAN 7.6.3): exporting the SAT problem, and checking a solution.

1. **Export, then import** a small goal, solved by the bundled CaDiCaL in the test: the proof is built, the goal is
   closed, and "Try this" offers the `exact` term and the pinned call.
2. **Exporting twice gives the same file**, and **the goal is unchanged** after an export (`guard_target`, then a proof).
3. **An assignment that breaks one clause is refused**, with the clause named; the mutation
   `solve_by_sat.importMutant = "check"` removes the check, and the refusal is then not given.
4. **A solution of another N is refused**; **`s UNSATISFIABLE`** gives the solver's answer, unchecked; a bare list of
   literals is read.
5. **The early exit** writes nothing and says so; **`(nodes := N)` is required**.
6. **Paths** are relative to the directory Lean runs in (here the repository's root); the package's version agrees with
   `lakefile.lean`'s (`lakefile.toml`'s until 10d-fix-3).

The files go to `.lake/m10fix2/` (small: a few kilobytes).

Run: `lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so Test/M10Export.lean` — success means no errors.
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

namespace M10Export

open Lean Elab Command SolveBySat

#eval IO.FS.createDirAll ".lake/m10fix2"

/-- Run the bundled solver on `cnf`, writing its output to `sol`; the exit status. -/
def solve (cnf sol : String) : IO UInt32 := do
  let out ← IO.Process.output { cmd := ← findSolver, args := #["-q", cnf] }
  IO.FS.writeFile sol out.stdout
  return out.exitCode

/-! ### 1. Export, solve, import -/

/--
info: solve_by_sat_export: wrote .lake/m10fix2/le.cnf: N = 5, 1.1k variables, 12.1k clauses, 0.2 MB; fingerprint 3a66b7b76f460c32. The goal is unchanged.
-/
#guard_msgs in
example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat_export ".lake/m10fix2/le.cnf" [Nat.le_trans] (nodes := 5)
  exact Nat.le_trans (Nat.le_trans h1 h2) h3

/-- info: 10 -/
#guard_msgs in
#eval solve ".lake/m10fix2/le.cnf" ".lake/m10fix2/le.sol"

/--
info: Try these:
  [apply] exact Nat.le_trans (Nat.le_trans h1 h2) h3
  [apply] solve_by_sat [Nat.le_trans] (nodes := 5)
solve_by_sat_import: the assignment satisfies every clause of the SAT problem (N = 5, 1.1k variables, 12.1k clauses); proof with 5 nodes
-/
#guard_msgs in
theorem le_imported (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat_import ".lake/m10fix2/le.sol" [Nat.le_trans] (nodes := 5)

/-- info: 'M10Export.le_imported' does not depend on any axioms -/
#guard_msgs in
#print axioms le_imported

-- the header
/--
info: c solve_by_sat_export: the SAT problem of one call (M10_PLAN 7.6.3)
c version 1.0.0
c N 5
c options iffEq=true rewrite=true eqTrans=true rewriteTrim=true rewriteMiddle=false rewriteLiberal=false cases=true induction=false byCases=false byContra=false nodeBounds=true exclusivePairs=true refinements=true inductionProofFields=false rewriteSymbols= inductionUsing=
c lemmas Nat.le_trans
c tagged ⏎
c variables 1141 clauses 12103
-/
#guard_msgs in
#eval show IO Unit from do
  let t ← IO.FS.readFile ".lake/m10fix2/le.cnf"
  for l in (t.splitOn "\n").take 7 do IO.println l

/-! ### 2. Twice the same file; the goal unchanged -/

example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat_export ".lake/m10fix2/le2.cnf" [Nat.le_trans] (nodes := 5)
  guard_target =ₛ x ≤ w
  exact Nat.le_trans (Nat.le_trans h1 h2) h3

/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  return (← IO.FS.readFile ".lake/m10fix2/le.cnf") == (← IO.FS.readFile ".lake/m10fix2/le2.cnf")

/-! ### 3. An assignment that breaks a clause -/

/-- Write `sol` with the variable of a clause's only true literal flipped (the first such clause), so that the clause is
broken; its number. -/
def breakOne (cnf sol out : String) : IO Nat := do
  let clauses := ((← IO.FS.readFile cnf).splitOn "\n").filter fun l => !l.startsWith "c" && !l.startsWith "p" && !l.isEmpty
  let lits := ((← IO.FS.readFile sol).splitOn "\n").filter (·.startsWith "v") |>.flatMap fun l =>
    ((l.drop 1).toString.splitOn " ").filterMap (·.toInt?)
  let val := fun (x : Int) => lits.contains x
  for i in [0:clauses.length] do
    let c := (clauses[i]!.splitOn " ").filterMap (·.toInt?) |>.filter (· != 0)
    let tru := c.filter val
    if tru.length == 1 then
      let v := tru[0]!
      let lits' := lits.map fun x => if x == v then -x else x
      IO.FS.writeFile out ("s SATISFIABLE\nv " ++ " ".intercalate (lits'.map toString) ++ " 0\n")
      return i + 1
  return 0

#eval show IO Unit from do discard <| breakOne ".lake/m10fix2/le.cnf" ".lake/m10fix2/le.sol" ".lake/m10fix2/le_bad.sol"

/--
error: solve_by_sat_import: the assignment in .lake/m10fix2/le_bad.sol does not satisfy the SAT problem built from this call: clause 1 of 12103 is not satisfied. What could differ from the export: the lemmas, the tags in scope, N, the options, the package's version (this one is 1.0.0).
-/
#guard_msgs in
example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat_import ".lake/m10fix2/le_bad.sol" [Nat.le_trans] (nodes := 5)

-- the mutation check: without the check of every clause, the broken assignment is not refused as such
/-- info: refused as not satisfying the SAT problem: false -/
#guard_msgs in
#eval show CommandElabM Unit from do
  let msgs ← withoutModifyingEnv do
    let before ← modifyGet fun st => (st.messages, { st with messages := {} })
    let .ok stx := Parser.runParserCategory (← getEnv) `command
      "set_option solve_by_sat.importMutant \"check\" in\nexample (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by\n  solve_by_sat_import \".lake/m10fix2/le_bad.sol\" [Nat.le_trans] (nodes := 5)"
      | throwError "parse"
    elabCommand stx
    let m := (← get).messages
    modify fun st => { st with messages := before }
    m.toList.mapM fun m => m.data.toString
  logInfo m!"refused as not satisfying the SAT problem: {msgs.any fun m => (m.splitOn "does not satisfy").length > 1}"

/-! ### 4. Another N; UNSATISFIABLE; a bare list -/

/--
error: solve_by_sat_import: the assignment in .lake/m10fix2/le.sol does not satisfy the SAT problem built from this call: it gives variable 781, and the problem has 780 variables. What could differ from the export: the lemmas, the tags in scope, N, the options, the package's version (this one is 1.0.0).
-/
#guard_msgs in
example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat_import ".lake/m10fix2/le.sol" [Nat.le_trans] (nodes := 4)

#eval IO.FS.writeFile ".lake/m10fix2/unsat.sol" "c from a solver\ns UNSATISFIABLE\n"

/--
error: solve_by_sat_import: the solver reports that no proof with at most 5 nodes exists in the class (s UNSATISFIABLE in .lake/m10fix2/unsat.sol). The tactic cannot check that answer.
-/
#guard_msgs in
example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat_import ".lake/m10fix2/unsat.sol" [Nat.le_trans] (nodes := 5)

-- a bare list of literals (no `s` line, no `v`)
#eval show IO Unit from do
  let t ← IO.FS.readFile ".lake/m10fix2/le.sol"
  let lits := (t.splitOn "\n").filter (·.startsWith "v") |>.map fun l => (l.drop 2).toString
  IO.FS.writeFile ".lake/m10fix2/le_bare.sol" ("\n".intercalate lits ++ "\n")

theorem le_bare (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  set_option solve_by_sat.suggest false in
  solve_by_sat_import ".lake/m10fix2/le_bare.sol" [Nat.le_trans] (nodes := 5)

/-! ### 5. The early exit; N required -/

#eval show IO Unit from do
  if ← System.FilePath.pathExists ".lake/m10fix2/early.cnf" then IO.FS.removeFile ".lake/m10fix2/early.cnf"

/-- info: solve_by_sat_export: no proof with at most 2 nodes exists in the class (the node bounds exclude every proof); nothing was written -/
#guard_msgs in
example (P Q R : Prop) (hp : P) (hq : Q) (hr : R) : P ∧ Q ∧ R := by
  solve_by_sat_export ".lake/m10fix2/early.cnf" (nodes := 2)
  exact ⟨hp, hq, hr⟩

/-- info: false -/
#guard_msgs in
#eval show IO Bool from do
  -- a file left by an earlier run would hide the test: the call above must not have written one now
  System.FilePath.pathExists ".lake/m10fix2/early.cnf"

/-- error: solve_by_sat_export: `(nodes := N)` is required -/
#guard_msgs in
example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat_export ".lake/m10fix2/x.cnf" [Nat.le_trans]
  exact Nat.le_trans (Nat.le_trans h1 h2) h3

/-! ### 6. Paths and the version -/

/-- info: relative to the directory Lean runs in: true -/
#guard_msgs in
#eval show IO Unit from do
  let cwd ← IO.currentDir
  IO.println s!"relative to the directory Lean runs in: {← (cwd / ".lake/m10fix2/le.cnf").pathExists}"

/-- info: lakefile.lean's version agrees: true -/
#guard_msgs in
#eval show IO Unit from do
  let t ← IO.FS.readFile "lakefile.lean"
  IO.println s!"lakefile.lean's version agrees: {(t.splitOn "\n").contains s!"  version := v!\"{packageVersion}\""}"

end M10Export
