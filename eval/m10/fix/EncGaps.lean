-- 10d-fix step 5 (the design note of step 3.4): the largest gap between two of the stoppable encoder's checks, measured
-- with a check that records the time of each call and never stops. The goal of M10Stop (`myAdd x y = myAdd y x`), with
-- phase 1's and phase 2's options and with byCases and byContra, encoding and DIMACS text timed separately.
-- Run compiled: `lake lean eval/m10/fix/EncGaps.lean`.
import SolveBySat

set_option Elab.async false
set_option maxHeartbeats 0

inductive myNat where
| zero : myNat
| succ : myNat → myNat

open myNat

def myAdd : myNat → myNat → myNat
| zero,   y => y
| succ x, y => succ (myAdd x y)

theorem myZeroAdd (x : myNat) : myAdd zero x = x := rfl
theorem mySuccAdd (x y : myNat) : myAdd (succ x) y = succ (myAdd x y) := rfl
theorem myAddZero (x : myNat) : myAdd x zero = x := by
  induction x with
  | zero => rfl
  | succ n ih => exact (mySuccAdd n zero).trans (congrArg succ ih)

open Lean Meta SolveBySat in
#eval show MetaM Unit from do
  let stmt ← withLocalDeclD `x (mkConst ``myNat) fun x => withLocalDeclD `y (mkConst ``myNat) fun y => do
    mkForallFVars #[x, y] (← mkEq (← mkAppM ``myAdd #[x, y]) (← mkAppM ``myAdd #[y, x]))
  let H := #[``myZeroAdd, ``mySuccAdd, ``myAddZero]
  let base : Options := (((((({} : Options).setBool `solve_by_sat.iffEq true).setBool `solve_by_sat.rewrite true).setBool
    `solve_by_sat.eqTrans true).setBool `solve_by_sat.rewriteTrim true).setBool `solve_by_sat.cases true)
  let p2 := ((base.setBool `solve_by_sat.rewriteMiddle true).setBool `solve_by_sat.induction true).setBool
    `solve_by_sat.inductionProofFields true
  let bc := (base.setBool `solve_by_sat.byCases true).setBool `solve_by_sat.byContra true
  for (name, o, Ns) in [("phase 1", base, [6, 10]), ("phase 2", p2, [6, 10, 14]), ("byCases, byContra", bc, [6, 8])] do
    let C ← withOptions (fun _ => o) <| compile stmt H (compileOptionsOf o)
    for N in Ns do
      let last ← IO.mkRef 0
      let maxGap ← IO.mkRef 0
      let count ← IO.mkRef 0
      let chk : BaseIO Bool := do
        let t ← IO.monoNanosNow
        let l ← last.get
        if l != 0 then maxGap.modify (max · (t - l))
        last.set t
        count.modify (· + 1)
        return false
      last.set (← IO.monoNanosNow)
      let t0 ← IO.monoNanosNow
      let some E ← (encodeStop C.forest N (encodeOptionsOf o) chk : BaseIO _) | throwError "stopped"
      let t1 ← IO.monoNanosNow
      let encGap := Nat.max (← maxGap.get) (t1 - (← last.get))
      let encCount ← count.get
      maxGap.set 0; count.set 0; last.set (← IO.monoNanosNow)
      let some _ ← (StopIO.run' E.cnf.toDimacsT chk : BaseIO _) | throwError "stopped"
      let t2 ← IO.monoNanosNow
      let txtGap := Nat.max (← maxGap.get) (t2 - (← last.get))
      IO.println s!"{name} N = {N}: {E.cnf.numClauses} clauses; encoding {(t1 - t0) / 1000000} ms, {encCount} checks, \
        largest gap {encGap / 1000} µs; DIMACS text {(t2 - t1) / 1000000} ms, {← count.get} checks, largest gap \
        {txtGap / 1000} µs"
