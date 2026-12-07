/-
9b-2 (the owner's request of 6 December 2026): a profile of M9Lean's `m9b_nested` at N = 9 with `cases`, with byCases
and byContra off and on. The steps are the tactic's (`solveCore`: compile, encode at N, solve, decode), each timed and
with the heartbeats it uses (`IO.getNumHeartbeats`, in thousands, the unit of `maxHeartbeats`); then the CNF's
variables and clauses, its clauses per family, and the objects the compiler made.

Run: `lake env lean Test/M9b2Profile.lean` (no heartbeat limit; about 15 minutes, most of it the setting with both
options on). The output is recorded in NOTES.md ("9b-2", step 6) and eval/m9b2/profile_m9b_nested.txt.
-/
import SolveBySat
import Test.Pin

open Lean Meta Elab SolveBySat

set_option maxHeartbeats 0

def profileOne (label : String) (copts : CompileOptions) (goal : Expr) (N : Nat) : MetaM Unit := do
  let hb := fun (a b : Nat) => (b - a) / 1000
  let t0 ← IO.monoMsNow
  let h0 ← IO.getNumHeartbeats
  let C ← compile goal #[] copts
  let t1 ← IO.monoMsNow
  let h1 ← IO.getNumHeartbeats
  let E := encode C.forest N {}
  let nCl := E.cnf.clauses.size
  let t2 ← IO.monoMsNow
  let h2 ← IO.getNumHeartbeats
  let r ← runSolver E.cnf
  let t3 ← IO.monoMsNow
  let h3 ← IO.getNumHeartbeats
  let dec ← match r with
    | .sat m => do discard <| decode C E m; pure "proved"
    | .unsat => pure "unsat"
  let t4 ← IO.monoMsNow
  let h4 ← IO.getNumHeartbeats
  let F := C.forest
  IO.println s!"== {label}: {dec} at N = {N}"
  IO.println s!"  compile {t1 - t0} ms, {hb h0 h1} heartbeats (thousands); encode {t2 - t1} ms, {hb h1 h2}; \
    solve {t3 - t2} ms, {hb h2 h3}; decode {t4 - t3} ms, {hb h3 h4}; total {t4 - t0} ms, {hb h0 h4}"
  IO.println s!"  forest: {F.goals.size} goal positions, {F.clauses.size} clauses, {F.cases.size} case positions; \
    elimination clauses {(F.clauses.filter (·.elim.isSome)).size}; excluded-middle clauses {C.ems.size}; \
    contradiction rules {C.contras.size}"
  IO.println s!"  CNF: {E.cnf.nVars} variables, {nCl} clauses"
  for (f, k) in E.cnf.familyCounts.toList do
    IO.println s!"    {f}: {k}"

#eval show TermElabM Unit from do
  let ty ← Term.elabTerm (← `(∀ (A B C : Prop), (A ∨ B) ∨ C → C ∨ B ∨ A)) none
  let goal ← instantiateMVars ty
  profileOne "cases (byCases, byContra off)" { SolveBySat.Pin.m9Off with cases := true } goal 9
  profileOne "cases, byCases, byContra" { SolveBySat.Pin.m9Off with cases := true, byCases := true, byContra := true } goal 9
