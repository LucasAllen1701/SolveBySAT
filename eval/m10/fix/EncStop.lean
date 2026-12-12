-- 10d-fix step 3.4: the pure encoder (`encode`, `toDimacs`) against the stoppable one (`encodeStop`, `toDimacsT` in
-- `StopIO`, with the call's check), on the goal of step 2.3: time and DIMACS text, at each N, in each phase.
-- The goal: `myAddComm`'s call
-- (`solve_by_sat! [myZeroAdd, mySuccAdd, myAddZero]`), with the defaults (phase 1) and with rewriteMiddle, induction
-- and its proof fields (phase 2). Run compiled: `lake lean eval/m10/fix/EncTimes.lean`.
import SolveBySat

set_option Elab.async false

inductive myNat where
| zero : myNat
| succ : myNat → myNat

notation "ℕ" => myNat

open myNat

def myAdd : ℕ → ℕ → ℕ
| zero,   y => y
| succ x, y => succ (myAdd x y)

theorem myZeroAdd (x : ℕ) : myAdd zero x = x := rfl
theorem mySuccAdd (x y : ℕ) : myAdd (succ x) y = succ (myAdd x y) := rfl
theorem myAddZero (x : ℕ) : myAdd x zero = x := by
  induction x with
  | zero => rfl
  | succ n ih => exact (mySuccAdd n zero).trans (congrArg succ ih)

open Lean Meta SolveBySat in
#eval show MetaM Unit from do
  let stmt ← withLocalDeclD `x (mkConst ``myNat) fun x => withLocalDeclD `y (mkConst ``myNat) fun y => do
    let l ← mkAppM ``myAdd #[x, y]
    let r ← mkAppM ``myAdd #[y, x]
    mkForallFVars #[x, y] (← mkEq l r)
  let H := #[``myZeroAdd, ``mySuccAdd, ``myAddZero]
  for (ph, o) in [("phase 1", ({} : Options)),
      ("phase 2", (((({} : Options).setBool `solve_by_sat.rewriteMiddle true).setBool `solve_by_sat.induction true).setBool
        `solve_by_sat.inductionProofFields true))] do
    let t0 ← IO.monoMsNow
    let C ← withOptions (fun _ => o) <| compile stmt H (compileOptionsOf o)
    IO.println s!"{ph}: compiled in {(← IO.monoMsNow) - t0} ms: {C.forest.goals.size} goal positions, {C.forest.clauses.size} clauses"
    let enc := encodeOptionsOf o
    let tk ← IO.CancelToken.new
    let chk := SolveBySat.stopCheck (some ((← IO.monoMsNow) + 3600000)) (some tk)
    for N in [1:11] do
      let t1 ← IO.monoMsNow
      let E := encode C.forest N enc
      let d := E.cnf.toDimacs
      let n := d.length
      let t2 ← IO.monoMsNow
      let some E' ← (encodeStop C.forest N enc chk : BaseIO _) | throwError "stopped"
      let some d' ← (StopIO.run' E'.cnf.toDimacsT chk : BaseIO _) | throwError "stopped"
      let n' := d'.length
      let t3 ← IO.monoMsNow
      IO.println s!"{ph} N = {N}: {E.cnf.clauses.size} clauses, pure {t2 - t1} ms, stoppable {t3 - t2} ms, same text {d == d' && n == n'}"
