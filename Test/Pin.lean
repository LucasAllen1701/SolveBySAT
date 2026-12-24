/-
The close of milestone 9 (M9_PLAN 6.14), the defaults stage, step 2: every test sets the milestone 9 options it was
written for, instead of relying on the tactic's defaults.

- `pin_option solve_by_sat.X v` (a command, `v` is `true`, `false`, a string or, since milestone 10, a number): sets the option for the rest of the file
  **unless it is already set**, by `-D` on the command line or by an earlier `set_option`. The Lean suites of
  `run_all.sh` switch one option with `-D` (`Test/m9b_lean.sh`'s `-Dsolve_by_sat.cases=true`, …); a plain
  `set_option` at the top of a file would override them, `pin_option` does not. Each Lean test file pins every
  milestone 9 option to the value it had when the file was written (every option off, `eqTrans` and `rewriteTrim` on),
  right after its imports; a test that needs another value sets it in its call or with `set_option … in`, as before.
- With the environment variable `SOLVE_BY_SAT_NO_PINS=1`, `pin_option` does nothing: the files run with the tactic's
  own defaults (the measurement of the defaults stage, `Test/m9end_lean.sh`; `-D` cannot leave an option unset, and
  unset is what makes `inductionProofFields` follow `induction`).
- Milestone 10 (M10_PLAN 2): every Lean test file written before it also pins the new options to the behaviour it was
  written for: `maxNodes` 10, `timeout` 0 (no time limit), `classical` false, `feedback` false (no lines on the standard
  error stream, no summary in the messages) and `suggest` false (no "Try this"). Its calls all give `(nodes := N)`
  (step 3 of 10a pinned the 12 that relied on the default N = 8).
- `SolveBySat.Pin.m9Off`: the compiler options of the same values, for the executables and the harness, which call
  `compile` directly (in place of `{}` or the default argument).
-/
import Lean
import SolveBySat

namespace SolveBySat.Pin

open Lean Elab Command

/-- Set an option for the rest of the file unless it is already set (by `-D` or an earlier `set_option`). -/
syntax (name := pinOption) "pin_option " ident ppSpace (ident <|> str <|> num) : command

@[command_elab pinOption] def elabPinOption : CommandElab := fun stx => do
  let name := stx[1].getId
  let v := stx[2]
  if (← getOptions).contains name then return
  if (← IO.getEnv "SOLVE_BY_SAT_NO_PINS") == some "1" then return
  let decl ← IO.toEIO (fun e => Exception.error stx (toString e)) (getOptionDecl name)
  let dv : DataValue ← match v.isStrLit?, v.isIdent with
    | some s, _ => pure (.ofString s)
    | none, false =>
      match v.isNatLit? with
      | some k => pure (.ofNat k)
      | none => throwErrorAt v "pin_option: expected true, false, a string or a number"
    | none, true =>
      match v.getId with
      | `true => pure (.ofBool true)
      | `false => pure (.ofBool false)
      | _ => throwErrorAt v "pin_option: expected true, false or a string"

  unless decl.defValue.sameCtor dv do
    throwErrorAt v "pin_option: {name} does not take a value of this kind"
  modifyScope fun sc => { sc with opts := sc.opts.insert name dv }

/-- Every milestone 9 compiler option at the value it had before the defaults stage: all off, `eqTrans` and
`rewriteTrim` on (the structure's defaults before 6.14). -/
def m9Off : CompileOptions :=
  { iffEq := false, rewrite := false, eqTrans := true, rewriteSymbols := none, rewriteLiberal := false,
    rewriteMiddle := false, rewriteMiddleVersion := none, rewriteTrim := true, cases := false, induction := false,
    inductionRaw := false, inductionUsing := #[], inductionProofFields := some false, byCases := false, byContra := false }

end SolveBySat.Pin
