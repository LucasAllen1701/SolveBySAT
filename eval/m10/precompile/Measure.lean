/-
10a-2 step 4 (M10_PLAN 7.1): the encoding, interpreted against compiled, on 10 goals: 5 from the Lean tests (three of 10a's
re-elaboration test, `Test/M9Lean.lean`'s `m9b_nested`, the goal of `Test/M10Heartbeats.lean`) and 5 from the benchmarks
(10a's re-elaboration test), with the options each needed and milestone 9's defaults.

`sbs_measure "key" [H] (options…)` compiles the goal as `solve_by_sat` does, then for each N from 1 to 10 encodes it
and writes the DIMACS text inline, as the call does on the command line, and records the time, the heartbeats
(thousands, the unit of `maxHeartbeats`), the CNF's size and a hash of its DIMACS text (the same text interpreted and
compiled shows that no CNF changed); then CaDiCaL on it with a 60 s limit (the answer, the time). After an encoding
over 120 s the larger N are not encoded. One JSON line per goal and N goes to `$M10_MEASURE_OUT`.

Interpreted: `lake env lean eval/m10/precompile/Measure.lean`; compiled: `lake lean eval/m10/precompile/Measure.lean`.
-/
import SolveBySat
import Test.MathBench2
import Test.MathBench3

open Lean Meta Elab Tactic SolveBySat

-- milestone 9's defaults, set explicitly
set_option solve_by_sat.iffEq true
set_option solve_by_sat.rewrite true
set_option solve_by_sat.eqTrans true
set_option solve_by_sat.rewriteTrim true
set_option solve_by_sat.cases true
set_option maxHeartbeats 0

syntax (name := sbsMeasure) "sbs_measure " str solveBySatArgs : tactic

def jstr (s : String) : String := (Json.str s).compress

@[tactic sbsMeasure] def evalMeasure : Tactic := fun stx => do
  let some key := stx[1].isStrLit? | throwUnsupportedSyntax
  let a ← parseArgs stx[2]
  let out := (← IO.getEnv "M10_MEASURE_OUT").getD "/dev/null"
  let mode := (← IO.getEnv "M10_MODE").getD "?"
  let stopEnc := (← IO.getEnv "M10_ENCODER") == some "stop"
  let opts := a.apply (← getOptions)
  let g ← (← getMainGoal).revertAll
  let goal ← g.withContext do instantiateMVars (← g.getType)
  let lines ← liftMetaM <| withOptions (fun _ => opts) <| g.withContext do
    let h0 ← IO.getNumHeartbeats
    let t0 ← IO.monoNanosNow
    let C ← compile goal a.H (compileOptionsOf opts)
    let cms := ((← IO.monoNanosNow) - t0) / 1000000
    let chb := ((← IO.getNumHeartbeats) - h0) / 1000
    let enc := encodeOptionsOf opts
    let mut lines := #[s!"\{\"key\":{jstr key},\"mode\":{jstr mode},\"N\":0,\"compile_ms\":{cms},\"compile_hb\":{chb}}"]
    let mut skip := false
    for N in [1:11] do
      if skip then
        lines := lines.push s!"\{\"key\":{jstr key},\"mode\":{jstr mode},\"N\":{N},\"skipped\":true}"
        continue
      let h1 ← IO.getNumHeartbeats
      let t1 ← IO.monoNanosNow
      -- 10d-fix step 5: `M10_ENCODER=stop` times the stoppable encoder the tactic runs with a time limit (`encodeStop`
      -- and `toDimacsT` under a check that reads the clock, as the call's check does), not the pure `encode`
      let (E, d) ← if stopEnc then do
          let dl := (← IO.monoMsNow) + 3600000
          let chk : BaseIO Bool := do return (← IO.monoMsNow) > dl
          let some E ← (encodeStop C.forest N enc chk : BaseIO _) | throwError "stopped"
          let some d ← (StopIO.run' E.cnf.toDimacsT chk : BaseIO _) | throwError "stopped"
          pure (E, d)
        else
          let E := encode C.forest N enc
          pure (E, E.cnf.toDimacs)
      let n := d.length + E.cnf.nVars
      let t2 ← IO.monoNanosNow
      let h2 ← IO.getNumHeartbeats
      let ems := (t2 - t1) / 1000000
      let ehb := (h2 - h1) / 1000
      if ems > 120000 then skip := true
      let mut ans := "early exit"
      let mut sms := 0
      unless E.info.earlyExit do
        let t3 ← IO.monoMsNow
        let r ← runSolverWith E.cnf (some (t3 + 60000)) none none (some d)
        sms := (← IO.monoMsNow) - t3
        ans := match r with
          | .sat _ => "sat" | .unsat => "unsat" | .timeout => "timeout" | .cancelled => "cancelled"
      lines := lines.push (s!"\{\"key\":{jstr key},\"mode\":{jstr mode},\"N\":{N},\"encode_ms\":{ems}," ++
        s!"\"encode_hb\":{ehb},\"vars\":{E.cnf.nVars},\"clauses\":{E.cnf.clauses.size},\"dimacs_hash\":{d.hash}," ++
        s!"\"n\":{n},\"answer\":{jstr ans},\"solve_ms\":{sms}}")
    return lines
  let h ← IO.FS.Handle.mk out .append
  for l in lines do h.putStrLn l
  h.flush
  logInfo m!"{key}: measured N = 1 to 10"
  g.admit

-- the Lean tests
example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  sbs_measure "M2 le_trans" [Nat.le_trans]
example (a b : Nat) : (¬ a ≤ b) = (b < a) := by
  sbs_measure "M9 not_le" [Nat.not_le]
example (f : Nat → Int) (a b c : Nat) (h₁ : a = b) (h₂ : b = c) : f a = f c := by
  sbs_measure "M9 rewrite_trans" []
example (A B C : Prop) : (A ∨ B) ∨ C → C ∨ B ∨ A := by
  sbs_measure "M9 m9b_nested" []
example (a b : Nat) : a = b ∨ a < b ∨ b < a := by
  sbs_measure "M10Heartbeats trichotomy" [Nat.lt_or_lt_of_ne] (byCases := true)
-- the benchmarks
example (a b : Nat) : a ≤ b ∨ b < a := by
  sbs_measure "bench order_le_or_lt" [Nat.lt_or_ge]
example {α : Type} (A B : α → Prop) : (∀ x, A x → B x) → (∃ x, A x) → ∃ x, B x := by
  sbs_measure "bench set_nonempty_mono" []
example (P : Nat → Nat → Prop) (h0 : ∀ m, P 0 m) (hs : ∀ k m, P k (m + 1) → P (k + 1) m) : ∀ n m, P n m := by
  sbs_measure "bench2 gen_shift" [] (induction := true)
example (P : Nat → Prop) (hs : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  sbs_measure "bench3 strong_basic" [] (induction := true) (inductionUsing := [Nat.strongRecOn])
example (A B : Prop) (h1 : A → B) (h2 : ¬A → B) : B := by
  sbs_measure "bench4 split_basic" [] (byCases := true)
