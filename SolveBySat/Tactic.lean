/-
SolveBySat.Tactic: `solve_by_sat [h₁, …] (nodes := N)`.

Reverts the whole local context so the goal is closed, compiles it with the listed
constants, encodes with node bound `N`, runs the SAT solver, and decodes. On UNSAT the
tactic fails with "no proof with at most N nodes". The decoded term closes the goal, so
the kernel checks it with the declaration.
-/
import Lean
import SolveBySat.Compile
import SolveBySat.Encode
import SolveBySat.Solver
import SolveBySat.Decode

/-- `@[solve_by_sat]` (M10_PLAN 7.6.1): adds the constant to every `solve_by_sat` call where the tag is in scope (after
the listed constants, by name); `solve_by_sat only […]` uses only its list. Global, `local` (`attribute [local
solve_by_sat] c`, to the end of the section or file) or `scoped` (where the namespace is open); `attribute
[-solve_by_sat] c` removes it. Every tagged lemma goes into every call where the tag is in scope, whether that call needs
it or not, and the SAT problem grows quickly with the number of lemmas: prefer `local` or `scoped` tags. -/
register_label_attr solve_by_sat

namespace SolveBySat

open Lean Meta Elab Tactic

register_option solve_by_sat.verbose : Bool := {
  defValue := false
  descr := "solve_by_sat: report the CNF size and the decoded proof skeleton"
}

register_option solve_by_sat.staticTyping : Bool := {
  defValue := true
  descr := "solve_by_sat (testing only): the static half of the typing rule of SPEC §6.8"
}

register_option solve_by_sat.typingClause : Bool := {
  defValue := true
  descr := "solve_by_sat (testing only): the typing clause of SPEC §6.8"
}

register_option solve_by_sat.forgetTypes : Bool := {
  defValue := false
  descr := "solve_by_sat (testing only): treat every type template as unknown, to exercise \
    the decoder's documented limitation for candidates of unknown type"
}

/-- Every type template unknown (testing only). -/
def Forest.forgetTypes (F : Forest) : Forest :=
  { F with varTypes := F.varTypes.map (fun (b, _) => (b, none)),
           groundTypes := F.groundTypes.map (fun (t, _) => (t, none)),
           goals := F.goals.map fun g => { g with tgtTypes := g.tgtTypes.map fun (p, _) => (p, none) },
           clauses := F.clauses.map fun c => { c with headTypes := c.headTypes.map fun (p, _) => (p, none) } }

register_option solve_by_sat.refinements : Bool := {
  defValue := true
  descr := "solve_by_sat: the refinements of SPEC §6.10 and the ladder at-most-one encoding"
}

register_option solve_by_sat.nodeBounds : Bool := {
  defValue := ({} : EncodeOptions).nodeBounds
  descr := "solve_by_sat: refinement R1 (milestone 8), node–clause bounds from least depth and least \
    proof size, with the early exit when no proof has at most N nodes; off if \
    solve_by_sat.refinements is off"
}

register_option solve_by_sat.exclusivePairs : Bool := {
  defValue := ({} : EncodeOptions).exclusivePairs
  descr := "solve_by_sat: refinement R2 (milestone 8), no decomposition clauses between two objects \
    at the same node that are never active together; off if solve_by_sat.refinements is off"
}

register_option solve_by_sat.iffEq : Bool := {
  defValue := ({} : CompileOptions).iffEq
  descr := "solve_by_sat: milestone 9a-1 (M9_PLAN 2.1), every clause with an `↔` head `L ↔ R`, on any \
    split path, also gives the clauses with heads `L = R` (by `propext`) and `R = L` (by `Eq.symm`); \
    on by default (M9_PLAN 6.14); in a call, the `rewrite` group sets it (`iff` and above)"
}

register_option solve_by_sat.iffEqMutant : Bool := {
  defValue := false
  descr := "solve_by_sat (testing only): the mutation check of M9_PLAN 2.2, the decoder's recipes of \
    the two `iffEq` paths swapped"
}

register_option solve_by_sat.rewrite : Bool := {
  defValue := ({} : CompileOptions).rewrite
  descr := "solve_by_sat: milestone 9a-2 (M9_PLAN 3.1), equality rules made per use: substitution and \
    congruence at the term positions on rewriting paths, and `Eq.refl`, `Eq.symm`, `Eq.trans` at each \
    type at which an equation occurs; on by default (M9_PLAN 6.14), with the strict selection; in a call, \
    the `rewrite` group sets it (`true` and above)"
}

register_option solve_by_sat.eqTrans : Bool := {
  defValue := ({} : CompileOptions).eqTrans
  descr := "solve_by_sat: with solve_by_sat.rewrite, the equality core includes `Eq.trans` \
    (M9_PLAN 3.1); a setting only (M10_PLAN 7.6.2)"
}

register_option solve_by_sat.rewriteSymbols : String := {
  defValue := ""
  descr := "solve_by_sat: with solve_by_sat.rewrite, the source symbols (constants, separated by \
    commas) in place of the automatic choice (M9_PLAN 3.1); empty: automatic; a setting only (M10_PLAN 7.6.2)"
}

register_option solve_by_sat.rewriteIneligibleMutant : Bool := {
  defValue := false
  descr := "solve_by_sat (testing only): the mutation check of M9_PLAN 3.2, rules also at positions \
    that are not term positions"
}

register_option solve_by_sat.rewriteContextMutant : Bool := {
  defValue := false
  descr := "solve_by_sat (testing only): the mutation check of M9_PLAN 3.2, each rule's proof taken \
    from a rule of the same kind, symbol and position in another context"
}

register_option solve_by_sat.rewriteLiberalFixMutant : Bool := {
  defValue := false
  descr := "solve_by_sat (testing only): the mutation check of M9_PLAN 6.7, step 1, the fix to the \
    liberal variant reverted (rules again at occurrences whose context has a loose bound variable)"
}

register_option solve_by_sat.rewriteLiberal : Bool := {
  defValue := ({} : CompileOptions).rewriteLiberal
  descr := "solve_by_sat: with solve_by_sat.rewrite, the liberal variant of selection (M9_DESIGN 6.5, \
    M9_PLAN 6.3): every term position of every node of every atom gets a rule, so an equation whose \
    matching side is a variable can be used; more rules, a larger CNF; in a call, \
    `(rewrite := liberal)`"
}

register_option solve_by_sat.rewriteMiddle : Bool := {
  defValue := ({} : CompileOptions).rewriteMiddle
  descr := "solve_by_sat: with solve_by_sat.rewrite, the middle variant of selection (M9_DESIGN 6.5, \
    M9_PLAN 6.7): strict selection plus the spines from each term of interest down to every node an \
    equation could rewrite there (a clause variable, or any node when an equation's side is a variable), \
    so an equation whose matching side is a variable can be used, with fewer rules than \
    solve_by_sat.rewriteLiberal; with rewriteLiberal also on, the liberal variant is used; in a \
    call, `(rewrite := middle)`"
}

register_option solve_by_sat.rewriteMiddleVersion : String := {
  defValue := ""
  descr := "solve_by_sat (testing only): the version of the middle variant solve_by_sat.rewriteMiddle uses, \
    `typed`, `untyped` or `reach` (M9_PLAN 6.7); empty: the chosen one"
}

register_option solve_by_sat.rewriteMiddleMutant : String := {
  defValue := ""
  descr := "solve_by_sat (testing only): a mutation of the middle variant's conditions (M9_PLAN 6.7, step 2): \
    `noReach`, `noStrict`, `noLeaf`, `noOpen`, `typeOff` or `typeInvert`"
}

register_option solve_by_sat.rewriteTrim : Bool := {
  defValue := ({} : CompileOptions).rewriteTrim
  descr := "solve_by_sat: with solve_by_sat.rewrite, generated rules that another kept clause \
    duplicates or covers are left out (M9_PLAN 6.3); every proof stays, at the same N"
}

register_option solve_by_sat.cases : Bool := {
  defValue := ({} : CompileOptions).cases
  descr := "solve_by_sat: milestone 9b (M9_PLAN 5.1), elimination clauses `Or.elim`, `Exists.elim` and \
    `False.elim` for every clause whose head, on a split path, is `A ∨ B` or `∃ x, A`: their case \
    children resume the goal with the case hypotheses; on by default (M9_PLAN 6.14); in a call, \
    the `cases` group sets it (`true` and above)"
}

register_option solve_by_sat.casesMutant : String := {
  defValue := ""
  descr := "solve_by_sat (testing only): a mutation check of M9_PLAN 5.2: `resume` (resume clauses and \
    links dropped), `eigUncond` (the eigenvariable constraint without its condition), `caseEig` (the \
    case eigenvariable's code dropped) or `resumeIntro` (`u` may name a resuming node)"
}

register_option solve_by_sat.induction : Bool := {
  defValue := ({} : CompileOptions).induction
  descr := "solve_by_sat: milestone 9c (M9_PLAN 6.8, 6.9), for each data binder of a goal whose type is a \
    non-indexed inductive type with data fields, one rule: structural induction if the type is recursive, case \
    analysis otherwise; its case children re-enter the goal with the binder substituted and the binders after it \
    introduced again; an instance binder (its type a class) never gets one (M9_PLAN 6.14); off by default; in a call, \
    `(cases := induction)` or `(cases := [p₁, …])`"
}

register_option solve_by_sat.inductionRaw : Bool := {
  defValue := false
  descr := "solve_by_sat (testing only, 9c): the raw `T.rec` / `T.casesOn` in place of a registered eliminator"
}

register_option solve_by_sat.inductionMutant : String := {
  defValue := ""
  descr := "solve_by_sat (testing only): a mutation check of M9_PLAN 6.8: `link` (the binder's slot linked to the \
    parent's, not set to the case's term), `ih` (an induction hypothesis with the binder for its field), `fresh` \
    (the binders after it keep the parent's values) or `subst` (a rule may apply at a substituted slot)"
}

register_option solve_by_sat.inductionUsing : String := {
  defValue := ""
  descr := "solve_by_sat: milestone 9c-2 (M9_PLAN 6.10), a comma list of induction principles (constants), meaningful \
    only with `induction`: each that passes the shape test `∀ params (motive : T params → Prop), minors → ∀ x, motive x` \
    gives one rule on every candidate binder whose type unifies with `T params`, unless a rule kept before it covers \
    it; empty by default; in a call, `(cases := [p₁, …])`"
}

register_option solve_by_sat.inductionProofFields : Bool := {
  defValue := false
  descr := "solve_by_sat: milestone 9c-2 (M9_PLAN 6.10), meaningful only with `induction`: the candidate test also \
    accepts types whose constructor fields are data or propositions (`Fin`, `Subtype`, `Vector`); a propositional \
    field becomes a case hypothesis of its case child. Unset (the default), it follows solve_by_sat.induction \
    (M9_PLAN 6.14); set (by set_option or -D), it is its value; in a call, the `cases` group sets it (M10_PLAN 7.6.2)"
}

register_option solve_by_sat.inductionUsingMutant : String := {
  defValue := ""
  descr := "solve_by_sat (testing only): a mutation check of M9_PLAN 6.10: `ihPrem` (an induction hypothesis of a \
    listed principle without its premises), `dropField` (the case hypotheses from proof fields left out), \
    `wrongField` (a case hypothesis with its fields rotated) or `params` (a listed principle's parameters unified with \
    another binder's type); 6.11: `noPreprocess` (case hypotheses without SPEC 4.1's preprocessing)"
}

register_option solve_by_sat.byCases : Bool := {
  defValue := ({} : CompileOptions).byCases
  descr := "solve_by_sat: milestone 9b-2 (M9_PLAN 6.12, 6.13), case splits on a proposition: every candidate p (a \
    target or clause head with no clause variable) gets the clause `p ∨ ¬p`, proved by `Classical.em p`, and its \
    `Or.elim`, in the innermost scope whose variables it uses. Proofs that use it are classical (they depend on \
    `Classical.choice`). In a call, `(classical := byCases)` or `(classical := true)`"
}

register_option solve_by_sat.byContra : Bool := {
  defValue := ({} : CompileOptions).byContra
  descr := "solve_by_sat: milestone 9b-2 (M9_PLAN 6.12, 6.13), proof by contradiction: every proposition goal T other \
    than `False` may be proved by `Classical.byContradiction` from `False` with the hypothesis `¬T`, whose use \
    resumes T. Proofs that use it are classical (they depend on `Classical.choice`). In a call, `(classical := byContra)` or \
    `(classical := true)`"
}

register_option solve_by_sat.byContraMutant : String := {
  defValue := ""
  descr := "solve_by_sat (testing only): a mutation check of M9_PLAN 6.12, 6.13: `link` (the resume premise of \
    `¬T` not linked to the node that applied the rule), `scope` (`¬T` usable outside its position), `sb` (9c's \
    substituted-slot literal not carried along the resume edge) or `em` (the decoder's excluded middle on `¬p`)"
}

register_option solve_by_sat.checkBounds : Bool := {
  defValue := false
  descr := "solve_by_sat (testing only): check that every node of a decoded proof satisfies R1's \
    node–clause bounds (M8_PLAN 3.4.5, the model check), whether or not R1 is on"
}

register_option solve_by_sat.stopMutant : String := {
  defValue := ""
  descr := "solve_by_sat (testing only): a mutation check of M10_PLAN 7.5, decision 3: `encoder` (the encoder never \
    checks for cancellation or the deadline: it runs to its end), `wait` (the call neither waits for an encoding it \
    stopped waiting for, nor lets it stop: the state before 10d-fix), or `solverLimit` (CaDiCaL gets no `-t`)"
}

register_option solve_by_sat.solveErrorMutant : String := {
  defValue := ""
  descr := "solve_by_sat: testing only (10d-fix-2, M10_PLAN 7.6.4, decision 1.2): inject an error while solving, at the \
    stage `write` (the SAT problem's file), `start` (the solver's process) or `read` (its answer)"
}

register_option solve_by_sat.spawnMutant : String := {
  defValue := ""
  descr := "solve_by_sat: testing only (10d-fix-3, M10_PLAN 7.7): `fork` starts the SAT solver with Lean's \
    `IO.Process.spawn` (a fork) everywhere, as before 10d-fix-3, in place of `posix_spawn`"
}

register_option solve_by_sat.nativeMutant : String := {
  defValue := ""
  descr := "solve_by_sat: testing only (10d-fix-4, M10_PLAN 7.8.1): `missing` answers as if the library's native code \
    were not loaded (a bare `lake env lean`), so that the call stops before it starts the SAT solver; `skip` leaves the \
    check out (the mutation check: a bare `lake env lean` aborts again)"
}

register_option solve_by_sat.outcomeLog : String := {
  defValue := ""
  descr := "solve_by_sat (testing only, 9a-4): append one line per call to this file: the call's position \
    and its outcome, with the least proof size (each smaller N solved until no proof) when proved"
}

/-- 9a-4 (testing only, `solve_by_sat.outcomeLog`): append the outcome of this call. -/
def logOutcome (what : String) : MetaM Unit := do
  let path := solve_by_sat.outcomeLog.get (← getOptions)
  if path.isEmpty then return
  let pos := (← getFileMap).toPosition ((← getRef).getPos?.getD 0)
  -- a call under a testing mutation is marked: its decoder errors are the mutation check's, not bugs
  let o ← getOptions
  let mutant := solve_by_sat.iffEqMutant.get o || solve_by_sat.rewriteContextMutant.get o ||
    solve_by_sat.rewriteIneligibleMutant.get o || !(solve_by_sat.casesMutant.get o).isEmpty ||
    solve_by_sat.rewriteLiberalFixMutant.get o || !(solve_by_sat.rewriteMiddleMutant.get o).isEmpty ||
    !(solve_by_sat.inductionMutant.get o).isEmpty || !(solve_by_sat.inductionUsingMutant.get o).isEmpty ||
    !(solve_by_sat.byContraMutant.get o).isEmpty
  let h ← IO.FS.Handle.mk path .append
  h.putStrLn s!"{← getFileName}:{pos.line}:{pos.column} {if mutant then "mutant " else ""}{what}"

/-- The compiler options from the `solve_by_sat.*` options. -/
def compileOptionsOf (opts : Options) : CompileOptions :=
  let syms := solve_by_sat.rewriteSymbols.get opts
  { iffEq := solve_by_sat.iffEq.get opts, iffEqMutant := solve_by_sat.iffEqMutant.get opts,
    rewrite := solve_by_sat.rewrite.get opts, eqTrans := solve_by_sat.eqTrans.get opts,
    rewriteSymbols := if syms.trimAscii.isEmpty then none else
      some ((syms.splitOn ",").toArray.map fun s => s.trimAscii.toString.toName),
    rewriteIneligibleMutant := solve_by_sat.rewriteIneligibleMutant.get opts,
    rewriteContextMutant := solve_by_sat.rewriteContextMutant.get opts,
    rewriteLiberal := solve_by_sat.rewriteLiberal.get opts,
    rewriteLiberalFixMutant := solve_by_sat.rewriteLiberalFixMutant.get opts,
    rewriteMiddle := solve_by_sat.rewriteMiddle.get opts,
    rewriteMiddleVersion := Rules.Middle.ofString? (solve_by_sat.rewriteMiddleVersion.get opts),
    rewriteMiddleMutant := solve_by_sat.rewriteMiddleMutant.get opts,
    rewriteTrim := solve_by_sat.rewriteTrim.get opts,
    cases := solve_by_sat.cases.get opts,
    induction := solve_by_sat.induction.get opts,
    inductionRaw := solve_by_sat.inductionRaw.get opts,
    ihMutant := solve_by_sat.inductionMutant.get opts == "ih",
    inductionUsing := let u := solve_by_sat.inductionUsing.get opts
      if u.trimAscii.isEmpty then #[] else (u.splitOn ",").toArray.map fun s => s.trimAscii.toString.toName,
    -- M9_PLAN 6.14: unset, it follows `induction` (`CompileOptions.proofFields`)
    inductionProofFields := if opts.contains `solve_by_sat.inductionProofFields then
      some (solve_by_sat.inductionProofFields.get opts) else none,
    inductionUsingMutant := solve_by_sat.inductionUsingMutant.get opts,
    byCases := solve_by_sat.byCases.get opts,
    byContra := solve_by_sat.byContra.get opts,
    emMutant := solve_by_sat.byContraMutant.get opts == "em" }

/-- 9b: the elimination clauses by kind, `Or.elim n, …` (kinds with none left out). -/
def Compiled.elimSummary (C : Compiled) : String :=
  let parts := #[ElimKind.or, .ex, .falso].filterMap fun k =>
    let n := (C.forest.clauses.filter (·.elim == some k)).size
    if n == 0 then none else some s!"{k.name} {n}"
  ", ".intercalate parts.toList

/-- 9a-2: the rules by kind and row, `kind: row n, …` (kinds and rows with none left out). -/
def Compiled.ruleSummary (C : Compiled) : String :=
  let kinds := #[Rules.Kind.subst, .congr, .refl, .symm, .trans]
  let rows := #[Rules.Row.ground, .root, .hvars]
  let parts := kinds.filterMap fun k =>
    let cs := rows.filterMap fun r =>
      let n := (C.rules.filter fun R => R.key.kind == k && R.key.row == r).size
      if n == 0 then none else some s!"{r.name} {n}"
    if cs.isEmpty then none else some s!"{k.name}: {", ".intercalate cs.toList}"
  "; ".intercalate parts.toList

/-- 9a-2: a rule as its clause, `name: head ← premise, …`. -/
def Compiled.ruleLine (C : Compiled) (R : RuleInfo) : String :=
  let cl := C.forest.clauses[R.clause]!
  let ps := cl.prems.toList.map fun g => toString C.forest.goals[g]!.tgt
  s!"{R.name}: {cl.head}{if ps.isEmpty then "" else " ← " ++ ", ".intercalate ps}"

/-- The solver was stopped by cancellation: raise Lean's interrupt. -/
def throwCancelled : MetaM α := do
  Core.checkInterrupted
  throwInterruptException

/-- 10d-fix-3 (testing only): whether `solve_by_sat.spawnMutant` asks for `IO.Process.spawn` in place of `posix_spawn`. -/
def forkOf (opts : Options) : Bool := solve_by_sat.spawnMutant.get opts == "fork"

/-- 10d-fix-4: `spawnAvailable ()`, evaluated by `evalConst`, which catches the C++ exception that Lean's interpreter
throws when the C function is missing. The constant evaluated is added to a copy of the environment only, so that it
has no compiled code and is evaluated when asked: a constant of the library would be initialized when its module is
loaded, and the modules' own shared libraries (loaded while the library is built) do not have the C functions. -/
unsafe def nativeProbeImpl : MetaM (Except String Bool) := withoutModifyingEnv do
  let n := `_solve_by_sat_native_probe
  addAndCompile <| .defnDecl {
    name := n, levelParams := [], type := mkConst ``Bool,
    value := mkApp (mkConst ``spawnAvailable) (mkConst ``Unit.unit),
    hints := .opaque, safety := .safe }
  return (← getEnv).evalConst Bool (← getOptions) n (checkMeta := false)

@[implemented_by nativeProbeImpl] opaque nativeProbe : MetaM (Except String Bool)

/-- 10d-fix-4: the answer of `nativeProbe`, once per process (`none` until asked). -/
initialize nativeProbeResult : IO.Ref (Option (Except String Bool)) ← IO.mkRef none

/-- 10d-fix-4 (M10_PLAN 7.8.1, item 3): whether the library's native code is loaded, so that the C functions that start
the solver (`SolveBySat/c/spawn.c`) can be called. It is not loaded in a bare `lake env lean FILE`, which interprets the
tactic: there the first call of a C function would abort Lean ("Could not find native implementation of external
declaration"). Returns the interpreter's message when it is not loaded. Testing only: `solve_by_sat.nativeMutant =
"missing"` answers as if it were not loaded, `"skip"` as if it were, without the check. -/
def nativeCodeLoaded : MetaM (Except String Unit) := do
  match solve_by_sat.nativeMutant.get (← getOptions) with
  | "missing" => return .error "(testing only: solve_by_sat.nativeMutant)"
  | "skip" => return .ok ()
  | _ => pure ()
  let r ← match ← nativeProbeResult.get with
    | some r => pure r
    | none =>
      let r ← nativeProbe
      nativeProbeResult.set (some r)
      pure r
  return match r with
    | .ok _ => .ok ()
    | .error e => .error e

/-- 10d-fix-4: before the solver is started, an error that says how to run the tactic compiled, when its native code is
not loaded (`nativeCodeLoaded`). -/
def ensureNativeCode : MetaM Unit := do
  if let .error e ← nativeCodeLoaded then
    throwError "solve_by_sat: the tactic's native code is not loaded, so it cannot start the SAT solver. This happens \
      with a bare `lake env lean FILE`, which runs the tactic in Lean's interpreter. Run the file in the editor, with \
      `lake build`, or with `lake lean FILE`.\n(Lean's message: {((e.splitOn "\n").headD e).trimAscii})"

/-- 10d-fix (M10_PLAN 7.5, decision 3.6): the number of encodings running, in every call (for the tests). -/
initialize encodingsRunning : IO.Ref Nat ← IO.mkRef 0

/-- 10d-fix (for the tests): `encodingsRunning` when each phase of a call started, in order. -/
initialize phaseStartEncodings : IO.Ref (Array Nat) ← IO.mkRef #[]

/-- 10d-fix (for the tests): the stages of the calls, with the time each started (`IO.monoMsNow`): `compiling`,
`compiled` (the compiler returned), `encoding`, `solving`, `decoding`, `pinned` (the pinned call's check), `exact` (the `exact` term's re-elaboration),
`done`. -/
initialize stageLog : IO.Ref (Array (String × Nat)) ← IO.mkRef #[]

/-- The stage the last call is in (for the tests). -/
def currentStage : BaseIO String := return ((← stageLog.get).back?.map (·.1)).getD ""

/-- Enter a stage (for the tests; at most 10,000 entries are kept). -/
def setStage (s : String) : BaseIO Unit := do
  let t ← IO.monoMsNow
  stageLog.modify fun l => (if l.size ≥ 10000 then l.extract 5000 l.size else l).push (s, t)

/-- The encoder's stop check (M10_PLAN 7.5, decision 3.2): the task was cancelled, the call's token is set, or the
deadline has passed. -/
def stopCheck (deadline? : Option Nat) (cancelTk? : Option IO.CancelToken) : BaseIO Bool := do
  if ← IO.checkCanceled then return true
  if let some tk := cancelTk? then
    if ← tk.isSet then return true
  if let some d := deadline? then
    if (← IO.monoMsNow) ≥ d then return true
  return false

/-- 10d-fix: an encoding without a task (the command line without a time limit, the testing-only paths), stopped when
the token is set (Lean's interrupt). -/
def encodeInline (P : Forest) (N : Nat) (enc : EncodeOptions) (mutant : String := "") : MetaM Encoding := do
  let tk? := (← readThe Core.Context).cancelTk?
  let chk : BaseIO Bool := if mutant == "encoder" || mutant == "wait" then pure false else stopCheck none tk?
  match ← (encodeStop P N enc chk : BaseIO _) with
  | some E => return E
  | none => throwCancelled

/-- Prove the closed type `goal` from the constants `H` with at most `N` nodes. -/
def solveCore (goal : Expr) (H : Array Name) (N : Nat) : MetaM Expr := do
  -- the defaults stage (M9_PLAN 6.14, testing only): the heartbeats of the call, before `outcomeLog`'s least-N search
  let hb0 ← IO.getNumHeartbeats
  let C ← compile goal H (compileOptionsOf (← getOptions))
  let C := if solve_by_sat.forgetTypes.get (← getOptions) then { C with forest := C.forest.forgetTypes } else C
  -- 9a-4 (testing only): the rules made and left out at this call (not part of the outcome)
  if C.opts.rewrite then logOutcome s!"# rules {C.rules.size} left out {C.ruleStats.trimmed.size}"
  if solve_by_sat.verbose.get (← getOptions) then
    for note in C.notes do logInfo note
    -- only when some were added, so that `verbose` says nothing new for a goal without `↔` heads
    let (g, l) := C.iffEqCounts
    if C.opts.iffEq && g + l > 0 then
      logInfo m!"solve_by_sat: iffEq: {g + l} propext paths added ({g} from constants of H, {l} from local hypotheses)"
    -- 9a-2: likewise only when some rules were made
    if C.opts.rewrite && !C.rules.isEmpty then
      logInfo m!"solve_by_sat: rewrite: {C.rules.size} rules ({C.ruleSummary})\n{"\n".intercalate (C.rules.toList.map C.ruleLine)}"
    -- 9a-4: the rules left out by rewriteTrim, by reason (only when some were)
    let tr := C.ruleStats.trimmed
    if C.opts.rewrite && C.opts.rewriteTrim && !tr.isEmpty then
      let nd := (tr.filter (·.2.2.1 == .duplicate)).size
      let lines := tr.toList.map fun (n, _, r, b) => s!"{n}: {r.name}, by {b}"
      logInfo m!"solve_by_sat: rewrite: {tr.size} rules left out (duplicate {nd}, covered {tr.size - nd})\n{"\n".intercalate lines}"
    -- 9b: the elimination clauses made, by kind, and what was left out
    if C.opts.cases then
      let lo := C.casesLeftOut
      logInfo m!"solve_by_sat: cases: elimination clauses {C.elimSummary}; {C.forest.cases.size} case positions\
        {if lo.isEmpty then "" else s!"; left out: {", ".intercalate (lo.toList.map (·.1))}"}"
    -- 9c: the rules made, and the binders that got none, with the reason
    if C.opts.induction then
      let rs := C.forest.clauses.filter (·.elim == some .induct)
      let lo := C.inductLeftOut
      logInfo m!"solve_by_sat: induction: {rs.size} rules\
        {if rs.isEmpty then "" else s!" ({", ".intercalate (rs.toList.map (·.name))})"}\
        {if lo.isEmpty then "" else s!"; no rule: {"; ".intercalate (lo.toList.map fun (n, w) => s!"{n}: {w}")}"}"
      -- 9c-2: the listed principles rejected by the shape test, and the rules left out as covered (only when some were)
      if !C.principlesRejected.isEmpty then
        logInfo m!"solve_by_sat: induction: principles rejected: {"; ".intercalate (C.principlesRejected.toList.map fun (n, w) => s!"{n}: {w}")}"
      if !C.inductCovered.isEmpty then
        logInfo m!"solve_by_sat: induction: rules left out (covered): {"; ".intercalate (C.inductCovered.toList.map fun (n, b) => s!"{n} by {b}")}"
    -- 9b-2: the excluded-middle clauses and the contradiction rules made
    if C.opts.byCases then
      let ls := C.ems.toList.map fun e => s!"{e.template} ({match e.scope with
        | .global => "global" | .goal g => s!"goal {g}" | .case j => s!"case {j}"})"
      logInfo m!"solve_by_sat: byCases: {C.ems.size} excluded-middle clauses\
        {if ls.isEmpty then "" else s!": {", ".intercalate ls}"}\
        {if C.emLeftOut.isEmpty then "" else s!"; left out: {"; ".intercalate (C.emLeftOut.toList.map fun (t, w) => s!"{t}: {w}")}"}"
    if C.opts.byContra then
      logInfo m!"solve_by_sat: byContra: {C.contras.size} contradiction rules"
  if N == 0 then
    throwError "solve_by_sat: no proof with at most {N} nodes exists in the class"
  let opts ← getOptions
  let base : EncodeOptions := { staticTyping := solve_by_sat.staticTyping.get opts,
                                typingClause := solve_by_sat.typingClause.get opts,
                                nodeBounds := solve_by_sat.nodeBounds.get opts,
                                exclusivePairs := solve_by_sat.exclusivePairs.get opts,
                                resumeMutant := solve_by_sat.casesMutant.get opts == "resume",
                                eigUncondMutant := solve_by_sat.casesMutant.get opts == "eigUncond",
                                caseEigMutant := solve_by_sat.casesMutant.get opts == "caseEig",
                                resumeIntroMutant := solve_by_sat.casesMutant.get opts == "resumeIntro",
                                reentryLinkMutant := solve_by_sat.inductionMutant.get opts == "link",
                                reentryFreshMutant := solve_by_sat.inductionMutant.get opts == "fresh",
                                substMutant := solve_by_sat.inductionMutant.get opts == "subst",
                                contraLinkMutant := solve_by_sat.byContraMutant.get opts == "link",
                                contraScopeMutant := solve_by_sat.byContraMutant.get opts == "scope",
                                contraSbMutant := solve_by_sat.byContraMutant.get opts == "sb" }
  let E ← encodeInline C.forest N (if solve_by_sat.refinements.get opts then base else base.allOff)
  -- R1's early exit: no proof has at most N nodes, so nothing was encoded or solved
  if E.info.earlyExit then
    if solve_by_sat.verbose.get opts then
      logInfo m!"solve_by_sat: early exit (node bounds): {match E.info.rootSize with
        | some k => s!"every proof has at least {k} nodes, more than N = {N}"
        | none => "no proof tree exists at any N"}"
    throwError "solve_by_sat: no proof with at most {N} nodes exists in the class"
  ensureNativeCode
  match ← runSolverWith E.cnf none (← readThe Core.Context).cancelTk? (fork := forkOf opts) with
  | .cancelled | .timeout => throwCancelled
  | .unsat => throwError "solve_by_sat: no proof with at most {N} nodes exists in the class"
  | .sat model =>
    let t ← decode C E model
    -- the model check of R1 (testing only): the pairs used satisfy the bounds
    if solve_by_sat.checkBounds.get opts then
      let B := NodeBounds.compute C.forest
      match readSkeleton C.forest E.vars model with
      | .error e => throwError "solve_by_sat: internal: {e}"
      | .ok sk =>
        for n in sk do
          unless B.gpLive N n.node n.goal && B.clLive N n.node n.clause do
            throwError "solve_by_sat: internal: node {n.node} of the decoded proof (goal position \
              {n.goal}, clause {n.clause}) violates the node bounds (M8_PLAN 3.4)"
          -- 9b: every case edge's zc (M9_PLAN 5.1)
          for (j, β) in C.forest.clauses[n.clause]!.cases.zip n.caseChildren do
            unless B.zcLive β j do
              throwError "solve_by_sat: internal: case child {β} (case position {j}) of the decoded proof \
                violates the node bounds (M9_PLAN 5.1)"
    if solve_by_sat.verbose.get (← getOptions) then
      if let .ok sk := readSkeleton C.forest E.vars model then
        logInfo m!"solve_by_sat: N = {N}, {E.cnf.nVars} variables, {E.cnf.clauses.size} clauses; \
          proof with {sk.size} nodes: {renderSkeleton C.forest sk 0}"
    -- 9a-4 (testing only): the least proof size, by solving each smaller N until there is no proof
    if !(solve_by_sat.outcomeLog.get opts).isEmpty then
      logOutcome s!"# heartbeats {((← IO.getNumHeartbeats) - hb0) / 1000}"
      let mut least := match readSkeleton C.forest E.vars model with | .ok sk => sk.size | .error _ => N
      let enc := if solve_by_sat.refinements.get opts then base else base.allOff
      while least > 1 do
        let E' ← encodeInline C.forest (least - 1) enc
        if E'.info.earlyExit then break
        ensureNativeCode
        match ← runSolverWith E'.cnf none (← readThe Core.Context).cancelTk? (fork := forkOf opts) with
        | .cancelled | .timeout => throwCancelled
        | .unsat => break
        | .sat m' =>
          match readSkeleton C.forest E'.vars m' with
          | .ok sk => least := min (least - 1) sk.size
          | .error _ => least := least - 1
      logOutcome s!"proof least {least}"
    return t

/-! ## Milestone 10 (M10_PLAN 2): the call around the encoder

The encoder and the compiler are unchanged: for a given N and options, the CNF is milestone 9's. Around them:

- **N search** (2.1): without `(nodes := N)`, the tactic compiles once and solves at N = s(root) (R1's lower bound, or
  1 without R1), s(root) + 1, …, up to `maxNodes`; the first satisfiable N gives the proof, minimal when every smaller
  N was answered UNSAT or excluded by the bounds. With `(nodes := N)`, one CNF for "at most N nodes", as before.
- **A time limit** (2.2): `timeout` seconds for the whole call (0: none); the solver gets the time left.
- **Feedback** (2.3): one line per N while the call runs (in the editor through the tactic's incremental snapshot,
  otherwise on the standard error stream), and a summary when it ends.
- **Cancellation** (2.4): the solver is killed within 50 ms of the elaboration's cancellation token being set
  (`runSolverWith`), and the token is checked between steps.
- **The heartbeat message** (2.5), **`solve_by_sat!`** (2.6), **`(classical := true)`** (2.7), **"Try this"** (2.8).
-/

register_option solve_by_sat.maxNodes : Nat := {
  defValue := 10
  descr := "solve_by_sat: milestone 10 (M10_PLAN 2.1), without `(nodes := N)`, the largest N the search tries; also \
    `(maxNodes := k)` in the tactic call"
}

register_option solve_by_sat.timeout : Nat := {
  defValue := 60
  descr := "solve_by_sat: milestone 10 (M10_PLAN 2.2, 7.4), the time limit of the whole call in seconds, default 60; \
    the SAT solver gets the time left. 0 means no limit: then nothing bounds a call or its solver. Also \
    `(timeout := s)` in the tactic call"
}

register_option solve_by_sat.feedback : Bool := {
  defValue := true
  descr := "solve_by_sat: milestone 10 (M10_PLAN 2.3), one line per N while the call runs (in the editor, or on the \
    standard error stream when the tactic has no incremental snapshot, as under `lake build`), and a summary when \
    it ends: each N tried, its CNF size, its time and its answer"
}

register_option solve_by_sat.classical : Bool := {
  defValue := false
  descr := "solve_by_sat: milestone 10 (M10_PLAN 2.7), turns on solve_by_sat.byCases and solve_by_sat.byContra (unless \
    the call gives the `classical` group); the proof may then depend on `Classical.choice`; in a call, \
    `(classical := true)`"
}

register_option solve_by_sat.suggest : Bool := {
  defValue := true
  descr := "solve_by_sat: milestone 10 (M10_PLAN 2.8), on success, \"Try this\" suggestions: the pinned call \
    (`solve_by_sat` with the constants of H the proof uses, `(nodes := k)` and the options it needed) and the proof \
    term as `exact …` when it elaborates again"
}

/-- The encoder options from the `solve_by_sat.*` options (as `solveCore` builds them). -/
def encodeOptionsOf (opts : Options) : EncodeOptions :=
  let base : EncodeOptions := { staticTyping := solve_by_sat.staticTyping.get opts,
                                typingClause := solve_by_sat.typingClause.get opts,
                                nodeBounds := solve_by_sat.nodeBounds.get opts,
                                exclusivePairs := solve_by_sat.exclusivePairs.get opts,
                                resumeMutant := solve_by_sat.casesMutant.get opts == "resume",
                                eigUncondMutant := solve_by_sat.casesMutant.get opts == "eigUncond",
                                caseEigMutant := solve_by_sat.casesMutant.get opts == "caseEig",
                                resumeIntroMutant := solve_by_sat.casesMutant.get opts == "resumeIntro",
                                reentryLinkMutant := solve_by_sat.inductionMutant.get opts == "link",
                                reentryFreshMutant := solve_by_sat.inductionMutant.get opts == "fresh",
                                substMutant := solve_by_sat.inductionMutant.get opts == "subst",
                                contraLinkMutant := solve_by_sat.byContraMutant.get opts == "link",
                                contraScopeMutant := solve_by_sat.byContraMutant.get opts == "scope",
                                contraSbMutant := solve_by_sat.byContraMutant.get opts == "sb" }
  if solve_by_sat.refinements.get opts then base else base.allOff

/-- A count for a feedback line: `812`, `12.3k`, `1.2M`. -/
def fmtCount (n : Nat) : String :=
  let dec (x d : Nat) : String := s!"{x / d}.{(x % d) * 10 / d}"
  if n < 1000 then toString n
  else if n < 1000000 then (if n < 100000 then dec n 1000 else toString (n / 1000)) ++ "k"
  else (if n < 100000000 then dec n 1000000 else toString (n / 1000000)) ++ "M"

/-- Milliseconds as seconds, `12.34`. -/
def fmtSecs (ms : Nat) : String :=
  let c := (ms % 1000) / 10
  s!"{ms / 1000}.{if c < 10 then "0" else ""}{c}"

/-! ### Feedback while the call runs (M10_PLAN 2.3) -/

/-- Where the lines of a running call go. In the editor, the tactic (marked `incremental`) resolves its own snapshot
with a chain of promises, each resolved with one line: the language server reports each as it is resolved, while the
tactic still runs (NOTES.md, "10a: the features", step 4). Without a snapshot (`lake build`, `lake env lean`, or the
tactic nested under a tactic that is not incremental), the lines go to the standard error stream. -/
structure Progress where
  on : Bool := false
  tail? : Option (IO.Ref (IO.Promise Language.SnapshotTree)) := none
  fileName : String := ""
  pos : Position := ⟨1, 0⟩
  /-- The lines so far (for the tests). -/
  lines : IO.Ref (Array String)

/-- Start the feedback of a call (resolving the tactic's snapshot, when there is one). -/
def Progress.start : TacticM Progress := do
  let lines ← IO.mkRef #[]
  let on := solve_by_sat.feedback.get (← getOptions)
  let fileName ← getFileName
  let pos := (← getFileMap).toPosition ((← getRef).getPos?.getD 0)
  if !on then return { lines }
  let some snap := (← readThe Term.Context).tacSnap? | return { on, fileName, pos, lines }
  let p0 ← IO.Promise.new
  let t0 : Language.SnapshotTask Language.SnapshotTree :=
    { stx? := none, reportingRange := .skip, cancelTk? := none, task := p0.resultD default }
  let fin : Tactic.TacticFinishedSnapshot := { diagnostics := .empty, moreSnaps := #[t0], state? := none }
  let ft : Language.SnapshotTask Tactic.TacticFinishedSnapshot :=
    { stx? := none, reportingRange := .skip, cancelTk? := none, task := .pure fin }
  let inner : Tactic.TacticParsedSnapshotInner Tactic.TacticParsedSnapshot :=
    { desc := "solve_by_sat", diagnostics := .empty, stx := ← getRef, finished := ft, inner? := none }
  snap.new.resolve { transformed := { raw := inner }, next := #[] }
  return { on, tail? := some (← IO.mkRef p0), fileName, pos, lines }

/-- One line while the call runs. -/
def Progress.line (P : Progress) (s : String) : IO Unit := do
  unless P.on do return
  P.lines.modify (·.push s)
  match P.tail? with
  | none => IO.eprintln s; (← IO.getStderr).flush
  | some r =>
    let nxt ← IO.Promise.new
    let d ← Language.Snapshot.Diagnostics.ofMessageLog
      (MessageLog.empty.add { fileName := P.fileName, pos := P.pos, severity := .information, data := s })
    let tn : Language.SnapshotTask Language.SnapshotTree :=
      { stx? := none, reportingRange := .skip, cancelTk? := none, task := nxt.resultD default }
    (← r.get).resolve (.mk { diagnostics := d } #[tn])
    r.set nxt

/-- End the chain of snapshots. -/
def Progress.close (P : Progress) : IO Unit := do
  if let some r := P.tail? then (← r.get).resolve (.mk { diagnostics := .empty } #[])

/-! ### One run: compile once, then each N -/

/-- The answer at one N. -/
inductive StepAnswer where
  | noProof
  | proof (size : Nat)
  | timeLimit
  | earlyExit
  /-- 10d-fix-2: an error while solving, in the stage given (`writing the SAT problem`, …). -/
  | error (stage : String)
  deriving Inhabited

structure NStep where
  N : Nat
  vars : Nat := 0
  clauses : Nat := 0
  ms : Nat := 0
  answer : StepAnswer
  deriving Inhabited

/-- How a run ended. -/
inductive Ended where
  /-- A proof at `N` (`minimal`: every smaller N was answered UNSAT or excluded by the bounds). -/
  | proof (t : Expr) (N : Nat) (minimal : Bool)
  /-- No proof with at most `k` nodes, certified (every N answered UNSAT, or excluded by the bounds). -/
  | noProof (k : Nat)
  /-- The time limit stopped the run at `N`; no proof with at most `k` nodes is certified. -/
  | timeLimit (k N : Nat)
  /-- 10d-fix-2 (M10_PLAN 7.6.4, decision 1.2): an error while solving at `N`, in `stage`, with the error's message. -/
  | error (N : Nat) (stage msg : String)
  deriving Inhabited

structure Run where
  C : Compiled
  /-- With R1: s(root) (`some none`: no proof tree at any N). Without: `none`. -/
  bound : Option (Option Nat)
  search : Bool
  compileMs : Nat
  steps : Array NStep := #[]
  ended : Ended
  totalMs : Nat
  /-- The skeleton of the proof, when there is one. -/
  skel : Array SkelNode := #[]
  /-- 10d-fix-2 (M10_PLAN 7.6.1): the tagged constants the call added to its list. -/
  tagged : Array Name := #[]

/-- What a run is doing, for the heartbeat message (M10_PLAN 2.5). -/
structure Doing where
  what : String := "compiling"
  N? : Option Nat := none
  /-- The largest CNF so far: (N, variables, clauses). -/
  largest? : Option (Nat × Nat × Nat) := none

/-- The heartbeat message (M10_PLAN 2.5). -/
def heartbeatMessage (d : Doing) : MetaM MessageData := do
  let lim := maxHeartbeats.get (← getOptions)
  let at_ := match d.N? with | some N => s!"at N = {N}, " | none => ""
  let size := match d.largest? with
    | some (N, v, c) => s!"the largest CNF so far has {fmtCount v} variables and {fmtCount c} clauses (N = {N})"
    | none => "no CNF was built yet"
  return m!"solve_by_sat: ran out of heartbeats {at_}while {d.what}; {size}.\n\
    The limit is maxHeartbeats = {lim} (thousands); raise it with `set_option maxHeartbeats <n> in` before the \
    declaration (0: no limit). A smaller H, a smaller N (`(nodes := N)` or `(maxNodes := k)`), or fewer options \
    reduce the cost."

/-- The verbose report of the compiled forest (as `solveCore` gives it). -/
def logVerboseCompiled (C : Compiled) : MetaM Unit := do
  for note in C.notes do logInfo note
  let (g, l) := C.iffEqCounts
  if C.opts.iffEq && g + l > 0 then
    logInfo m!"solve_by_sat: iffEq: {g + l} propext paths added ({g} from constants of H, {l} from local hypotheses)"
  if C.opts.rewrite && !C.rules.isEmpty then
    logInfo m!"solve_by_sat: rewrite: {C.rules.size} rules ({C.ruleSummary})\n{"\n".intercalate (C.rules.toList.map C.ruleLine)}"
  let tr := C.ruleStats.trimmed
  if C.opts.rewrite && C.opts.rewriteTrim && !tr.isEmpty then
    let nd := (tr.filter (·.2.2.1 == .duplicate)).size
    let lines := tr.toList.map fun (n, _, r, b) => s!"{n}: {r.name}, by {b}"
    logInfo m!"solve_by_sat: rewrite: {tr.size} rules left out (duplicate {nd}, covered {tr.size - nd})\n{"\n".intercalate lines}"
  if C.opts.cases then
    let lo := C.casesLeftOut
    logInfo m!"solve_by_sat: cases: elimination clauses {C.elimSummary}; {C.forest.cases.size} case positions\
      {if lo.isEmpty then "" else s!"; left out: {", ".intercalate (lo.toList.map (·.1))}"}"
  if C.opts.induction then
    let rs := C.forest.clauses.filter (·.elim == some .induct)
    let lo := C.inductLeftOut
    logInfo m!"solve_by_sat: induction: {rs.size} rules\
      {if rs.isEmpty then "" else s!" ({", ".intercalate (rs.toList.map (·.name))})"}\
      {if lo.isEmpty then "" else s!"; no rule: {"; ".intercalate (lo.toList.map fun (n, w) => s!"{n}: {w}")}"}"
    if !C.principlesRejected.isEmpty then
      logInfo m!"solve_by_sat: induction: principles rejected: {"; ".intercalate (C.principlesRejected.toList.map fun (n, w) => s!"{n}: {w}")}"
    if !C.inductCovered.isEmpty then
      logInfo m!"solve_by_sat: induction: rules left out (covered): {"; ".intercalate (C.inductCovered.toList.map fun (n, b) => s!"{n} by {b}")}"
  if C.opts.byCases then
    let ls := C.ems.toList.map fun e => s!"{e.template} ({match e.scope with
      | .global => "global" | .goal g => s!"goal {g}" | .case j => s!"case {j}"})"
    logInfo m!"solve_by_sat: byCases: {C.ems.size} excluded-middle clauses\
      {if ls.isEmpty then "" else s!": {", ".intercalate ls}"}\
      {if C.emLeftOut.isEmpty then "" else s!"; left out: {"; ".intercalate (C.emLeftOut.toList.map fun (t, w) => s!"{t}: {w}")}"}"
  if C.opts.byContra then
    logInfo m!"solve_by_sat: byContra: {C.contras.size} contradiction rules"

/-- R1's model check (testing only, `solve_by_sat.checkBounds`), as in `solveCore`. -/
def checkModelBounds (C : Compiled) (E : Encoding) (N : Nat) (model : Array Bool) : MetaM Unit := do
  let B := NodeBounds.compute C.forest
  match readSkeleton C.forest E.vars model with
  | .error e => throwError "solve_by_sat: internal: {e}"
  | .ok sk =>
    for n in sk do
      unless B.gpLive N n.node n.goal && B.clLive N n.node n.clause do
        throwError "solve_by_sat: internal: node {n.node} of the decoded proof (goal position \
          {n.goal}, clause {n.clause}) violates the node bounds (M8_PLAN 3.4)"
      for (j, β) in C.forest.clauses[n.clause]!.cases.zip n.caseChildren do
        unless B.zcLive β j do
          throwError "solve_by_sat: internal: case child {β} (case position {j}) of the decoded proof \
            violates the node bounds (M9_PLAN 5.1)"

/-- Encode at `N` (and write the DIMACS text) on a dedicated thread, waiting for it while the deadline has not passed
and the token is not set: `.error false` at the deadline, `.error true` on cancellation. 10d-fix (M10_PLAN 7.5,
decision 3.2): the encoder checks the deadline, the token and the task's cancellation as it works (`encodeStop`), and
the call **waits for the task to end** before it returns, so that no encoding outlives the call. Without a deadline,
the task's heartbeats are added to the calling thread's; with one, they are not (M10_PLAN 7.2, decision 1): the time
limit and cancellation bound it. `mutant` (testing only, `solve_by_sat.stopMutant`): `encoder` removes the encoder's
check, `wait` removes the check and the wait (the state before 10d-fix). -/
def encodeTask (P : Forest) (N : Nat) (enc : EncodeOptions) (deadline? : Option Nat)
    (cancelTk? : Option IO.CancelToken) (mutant : String := "") : IO (Except Bool (Encoding × String)) := do
  let chk : BaseIO Bool := if mutant == "encoder" || mutant == "wait" then pure false else stopCheck deadline? cancelTk?
  let t ← IO.asTask (prio := .dedicated) do
    encodingsRunning.modify (· + 1)
    try
      let h0 ← IO.getNumHeartbeats
      let some E ← encodeStop P N enc chk | return none
      let some d ← StopIO.run' E.cnf.toDimacsT chk | return none
      let h1 ← IO.getNumHeartbeats
      return some (E, d, h1 - h0)
    finally
      encodingsRunning.modify (· - 1)
  let stopped (cancelled : Bool) : IO (Except Bool (Encoding × String)) := do
    IO.cancel t
    unless mutant == "wait" do
      let _ ← IO.wait t
    return .error cancelled
  let mut wait := 1
  repeat
    if ← IO.hasFinished t then break
    let cancelled ← match cancelTk? with
      | some tk => tk.isSet
      | none => pure false
    if cancelled || (← IO.checkCanceled) then
      return ← stopped true
    if let some d := deadline? then
      if (← IO.monoMsNow) ≥ d then
        return ← stopped false
    IO.sleep wait.toUInt32
    wait := min 50 (2 * wait)
  match ← IO.ofExcept t.get with
  | some (E, d, hb) =>
    if deadline?.isNone then IO.addHeartbeats hb
    return .ok (E, d)
  | none =>
    -- the encoder stopped itself before the loop above saw why
    let cancelled ← match cancelTk? with
      | some tk => tk.isSet
      | none => pure false
    if cancelled || (← IO.checkCanceled) then return .error true
    return .error false

/-- Between the steps of a call: cancellation, and in the N search (`search`) the heartbeat limit too. -/
def checkLimits (search : Bool) : MetaM Unit :=
  if search then Core.checkSystem "solve_by_sat" else Core.checkInterrupted

/-- Compile `goal` with `H` and solve at `N` (given), or at each N of the search. `t0` is the start of the call
(`IO.monoMsNow`), from which the time limit counts. Errors of the compiler propagate; the heartbeat limit gives the
message of M10_PLAN 2.5. -/
def runPhase (goal : Expr) (H : Array Name) (nodes? : Option Nat) (P : Progress) (t0 : Nat)
    (tagged : Array Name := #[]) : MetaM Run := do
  let opts ← getOptions
  let doing ← IO.mkRef ({} : Doing)
  tryCatchRuntimeEx (go opts doing) fun e => do
    if e.isMaxHeartbeat then throwError (← heartbeatMessage (← doing.get)) else throw e
where
  go (opts : Options) (doing : IO.Ref Doing) : MetaM Run := do
    let hb0 ← IO.getNumHeartbeats
    let timeout := solve_by_sat.timeout.get opts
    let deadline? := if timeout == 0 then none else some (t0 + 1000 * timeout)
    let cancelTk? := (← readThe Core.Context).cancelTk?
    let cmdline := Lean.internal.cmdlineSnapshots.get opts
    let mutant := solve_by_sat.stopMutant.get opts
    setStage "compiling"
    -- 10d-fix-2 (M10_PLAN 7.6.1): a tagged constant the compiler rejects is left out with a note
    let C ← compile goal H (compileOptionsOf opts) (tolerant := tagged)
    setStage "compiled"
    let C := if solve_by_sat.forgetTypes.get opts then { C with forest := C.forest.forgetTypes } else C
    if C.opts.rewrite then logOutcome s!"# rules {C.rules.size} left out {C.ruleStats.trimmed.size}"
    let verbose := solve_by_sat.verbose.get opts
    if verbose then
      if !tagged.isEmpty then
        logInfo m!"solve_by_sat: tagged constants (@[solve_by_sat]) in this call: {", ".intercalate (tagged.toList.map toString)}"
      logVerboseCompiled C
    else
      -- the notes of the tagged constants left out are given without `verbose` too
      for n in C.notes do
        if (← n.toString).startsWith "solve_by_sat: the tagged constant" then logInfo n
    let compileMs := (← IO.monoMsNow) - t0
    let enc := encodeOptionsOf opts
    let bound : Option (Option Nat) := if enc.nodeBounds then some ((enc.bounds C.forest).s[0]?.join) else none
    let search := nodes?.isNone
    let maxN := solve_by_sat.maxNodes.get opts
    let finish (steps : Array NStep) (ended : Ended) (skel : Array SkelNode := #[]) : MetaM Run := do
      return { C, bound, search, compileMs, steps, ended, totalMs := (← IO.monoMsNow) - t0, skel, tagged }
    -- the Ns to try
    let Ns : Array Nat ← match nodes? with
      | some N =>
        if N == 0 then throwError "solve_by_sat: no proof with at most {N} nodes exists in the class"
        pure #[N]
      | none =>
        match bound with
        | some none =>
          if verbose then logInfo m!"solve_by_sat: early exit (node bounds): no proof tree exists at any N"
          P.line s!"solve_by_sat: no proof tree exists at any N (node bounds)"
          return ← finish #[] (.noProof maxN)
        | some (some k) =>
          if k > maxN then
            if verbose then
              logInfo m!"solve_by_sat: early exit (node bounds): every proof has at least {k} nodes, more than \
                maxNodes = {maxN}"
            P.line s!"solve_by_sat: every proof has at least {k} nodes, more than maxNodes = {maxN} (node bounds)"
            return ← finish #[] (.noProof maxN)
          pure ((List.range (maxN + 1 - max k 1)).toArray.map (· + max k 1))
        | none => pure ((List.range maxN).toArray.map (· + 1))
    let mut steps : Array NStep := #[]
    for N in Ns do
      Core.checkInterrupted
      if let some d := deadline? then
        if (← IO.monoMsNow) ≥ d then
          return ← finish steps (.timeLimit (N - 1) N)
      doing.modify fun s => { s with what := "encoding", N? := some N }
      setStage "encoding"
      let ts ← IO.monoMsNow
      -- with a time limit, or in the editor, the encoding (pure code, which cannot check for cancellation) runs as a
      -- task that the call stops waiting for at the deadline or on cancellation; its heartbeats are added to the
      -- call's only when there is no time limit (M10_PLAN 7.2, decision 1). Otherwise (the command line with no time
      -- limit) it runs inline, as in milestone 9, and its heartbeats count.
      let (E, dimacs?) ← if deadline?.isSome || !cmdline then
          match ← encodeTask C.forest N enc deadline? cancelTk? mutant with
          | .ok r => pure (r.1, some r.2)
          | .error true => throwCancelled
          | .error false =>
            steps := steps.push { N, ms := (← IO.monoMsNow) - ts, answer := .timeLimit }
            return ← finish steps (.timeLimit (N - 1) N)
        else pure (← encodeInline C.forest N enc mutant, none)
      let (v, c) := (E.cnf.nVars, E.cnf.clauses.size)
      -- the heartbeat limit is checked here only in the N search: with `(nodes := N)` the call keeps milestone 9's
      -- behaviour, where nothing checked it between the (pure) encoding and the solver (NOTES.md, 10a, the heartbeat
      -- regression), so that an N = N call gives the same answer as before
      checkLimits search
      doing.modify fun s => { s with what := "solving", largest? := match s.largest? with
        | some (_, _, c') => if c > c' then some (N, v, c) else s.largest?
        | none => some (N, v, c) }
      -- R1's early exit: no proof has at most N nodes, so nothing was encoded or solved
      if E.info.earlyExit then
        if verbose then
          logInfo m!"solve_by_sat: early exit (node bounds): {match E.info.rootSize with
            | some k => s!"every proof has at least {k} nodes, more than N = {N}"
            | none => "no proof tree exists at any N"}"
        steps := steps.push { N, answer := .earlyExit }
        continue
      ensureNativeCode
      P.line s!"solve_by_sat: N = {N}: {fmtCount v} variables, {fmtCount c} clauses, solving…"
      setStage "solving"
      -- 10d-fix-2 (M10_PLAN 7.6.4, decision 1.2): an error while solving ends the run, with its stage
      let r ← runSolverStaged E.cnf deadline? cancelTk? (dimacs? := dimacs?) (timeLimit := mutant != "solverLimit")
        (inject := solve_by_sat.solveErrorMutant.get opts) (fork := forkOf opts)
      let r ← match r with
        | .ok r => pure r
        | .error (stage, msg) =>
          steps := steps.push { N, vars := v, clauses := c, ms := (← IO.monoMsNow) - ts, answer := .error stage }
          return ← finish steps (.error N stage msg)
      match r with
      | .cancelled => throwCancelled
      | .timeout =>
        steps := steps.push { N, vars := v, clauses := c, ms := (← IO.monoMsNow) - ts, answer := .timeLimit }
        return ← finish steps (.timeLimit (N - 1) N)
      | .unsat =>
        steps := steps.push { N, vars := v, clauses := c, ms := (← IO.monoMsNow) - ts, answer := .noProof }
      | .sat model =>
        checkLimits search
        doing.modify fun s => { s with what := "decoding" }
        setStage "decoding"
        let t ← decode C E model
        if solve_by_sat.checkBounds.get opts then checkModelBounds C E N model
        let sk := match readSkeleton C.forest E.vars model with | .ok sk => sk | .error _ => #[]
        if verbose then
          logInfo m!"solve_by_sat: N = {N}, {E.cnf.nVars} variables, {E.cnf.clauses.size} clauses; \
            proof with {sk.size} nodes: {renderSkeleton C.forest sk 0}"
        steps := steps.push { N, vars := v, clauses := c, ms := (← IO.monoMsNow) - ts, answer := .proof sk.size }
        -- 9a-4 (testing only): the least proof size, by solving each smaller N until there is no proof
        if !(solve_by_sat.outcomeLog.get opts).isEmpty then
          logOutcome s!"# heartbeats {((← IO.getNumHeartbeats) - hb0) / 1000}"
          let mut least := if sk.isEmpty then N else sk.size
          while least > 1 do
            let E' ← encodeInline C.forest (least - 1) enc mutant
            if E'.info.earlyExit then break
            ensureNativeCode
            match ← runSolverWith E'.cnf none cancelTk? (fork := forkOf opts) with
            | .cancelled | .timeout => throwCancelled
            | .unsat => break
            | .sat m' =>
              match readSkeleton C.forest E'.vars m' with
              | .ok sk => least := min (least - 1) sk.size
              | .error _ => least := least - 1
          logOutcome s!"proof least {least}"
        let minimal := search && steps.all fun s => match s.answer with
          | .noProof | .earlyExit | .proof _ => true | .timeLimit | .error _ => false
        return ← finish steps (.proof t N minimal) sk
    -- every N answered: no proof
    finish steps (.noProof (Ns.back?.getD 0))

/-- Whether the run's options make a classical proof possible. -/
def classicalOn (opts : Options) : Bool := solve_by_sat.byCases.get opts || solve_by_sat.byContra.get opts

/-- The summary of a run (M10_PLAN 2.3): each N tried, its CNF size, its time and its answer. -/
def Run.summary (R : Run) (opts : Options) (who : String := "solve_by_sat") : String := Id.run do
  let timeout := solve_by_sat.timeout.get opts
  let mode := if R.search then s!"N search up to maxNodes = {solve_by_sat.maxNodes.get opts}" else
    match R.steps[0]? with | some s => s!"N = {s.N} given" | none => "N given"
  let lim := if timeout == 0 then "no time limit" else s!"time limit {timeout} s"
  let mut ls : Array String := #[s!"{who}: summary ({mode}, {lim}):",
    s!"  compiled in {fmtSecs R.compileMs} s: {R.C.forest.goals.size} goal positions, {R.C.forest.clauses.size} clauses"]
  if R.search then
    match R.bound with
    | some none => ls := ls.push "  node bounds: no proof tree exists at any N"
    | some (some k) => if k > 1 then ls := ls.push s!"  N < {k}: no proof (node bounds: every proof has at least {k} nodes)"
    | none => pure ()
  for s in R.steps do
    let a := match s.answer with
      | .noProof => "no proof"
      | .proof k => s!"proof with {k} nodes"
      | .timeLimit => "stopped by the time limit"
      | .earlyExit => "no proof (node bounds)"
      | .error stage => s!"an error while {stage}"
    ls := ls.push (match s.answer with
      | .earlyExit => s!"  N = {s.N}: {a}"
      | .timeLimit => if s.clauses == 0 then s!"  N = {s.N}: stopped by the time limit while encoding, {fmtSecs s.ms} s"
        else s!"  N = {s.N}: {fmtCount s.vars} variables, {fmtCount s.clauses} clauses, {fmtSecs s.ms} s, {a}"
      | _ => s!"  N = {s.N}: {fmtCount s.vars} variables, {fmtCount s.clauses} clauses, {fmtSecs s.ms} s, {a}")
  match R.ended with
  | .proof _ N minimal =>
    if !R.search then ls := ls.push s!"  N = {N} was given: the proof is not minimised"
    if R.search then
      if !minimal then ls := ls.push "  the proof is not certified minimal: a smaller N hit a limit"
      else if N > 1 then ls := ls.push s!"  the proof is minimal: no proof with fewer than {N} nodes exists in the class"
  | _ => pure ()
  if classicalOn opts then
    ls := ls.push "  classical: byCases or byContra is on, so the proof may depend on `Classical.choice`"
  -- 10d-fix-2 (M10_PLAN 7.6.1): the tagged constants, when the call has some
  if !R.tagged.isEmpty then
    let used := match R.ended with
      | .proof t .. => s!", {(R.tagged.filter t.getUsedConstants.contains).size} used by the proof"
      | _ => ""
    let lo := R.C.taggedLeftOut.size
    ls := ls.push s!"  tagged constants (@[solve_by_sat]): {R.tagged.size} in the call{used}\
      {if lo == 0 then "" else s!", {lo} left out"}"
  ls := ls.push s!"  total {fmtSecs R.totalMs} s"
  return "\n".intercalate ls.toList

/-- The failure message of a run that found no proof (M10_PLAN 2.1, 2.2). -/
def Run.failure (R : Run) (opts : Options) : String :=
  let timeout := solve_by_sat.timeout.get opts
  let more := s!"The time limit of {timeout} s was reached: allow more time with `(timeout := s)` in the call or \
    `set_option solve_by_sat.timeout s` (0: no limit)."
  match R.ended with
  | .noProof k => s!"solve_by_sat: no proof with at most {k} nodes exists in the class"
  | .timeLimit k N =>
    if R.search then s!"solve_by_sat: no proof with at most {k} nodes; stopped at N = {N} after {fmtSecs R.totalMs} s\n{more}"
    else s!"solve_by_sat: stopped at N = {N} after {fmtSecs R.totalMs} s, before the solver answered\n{more}"
  | .error N stage msg =>
    s!"solve_by_sat: an error at N = {N} while {stage}: {msg}\n\
      The call stopped there. What to do: split the goal into smaller steps with `have`, give a smaller N \
      (`(nodes := N)` or `(maxNodes := k)`), or use fewer lemmas or options; see \"An error while solving\" in the \
      README's Troubleshooting."
  | .proof .. => "solve_by_sat: internal: a proof is not a failure"

/-! ### The call -/

/-! #### The call's options (10d-fix-2, M10_PLAN 7.6.2): three plain options and three groups

`nodes`, `maxNodes` and `timeout` take a number. The groups `rewrite`, `cases` and `classical` each set several of the
`solve_by_sat.*` switches at once, as the table of 7.6.2 says, and nothing else; the values of `rewrite` and `cases` are
ordered from least to most, each turning on what the ones before it do. A group the call does not give leaves its
switches as they are in scope (`set_option`, or the defaults). -/

/-- The values of the group `rewrite`. -/
inductive RewriteLevel where
  | off | iff | on | middle | liberal
  deriving BEq, Inhabited, Repr

/-- The values of the group `cases`; `using ps` lists induction principles. -/
inductive CasesLevel where
  | off | on | induction | using (ps : Array Name)
  deriving BEq, Inhabited, Repr

/-- The values of the group `classical`. -/
inductive ClassicalLevel where
  | off | byCases | byContra | on
  deriving BEq, Inhabited, Repr

def RewriteLevel.text : RewriteLevel → String
  | .off => "false" | .iff => "iff" | .on => "true" | .middle => "middle" | .liberal => "liberal"

def CasesLevel.text : CasesLevel → String
  | .off => "false" | .on => "true" | .induction => "induction"
  | .using ps => s!"[{", ".intercalate (ps.toList.map toString)}]"

def ClassicalLevel.text : ClassicalLevel → String
  | .off => "false" | .byCases => "byCases" | .byContra => "byContra" | .on => "true"

/-- `(iffEq, rewrite, rewriteMiddle, rewriteLiberal)` of each value of `rewrite` (7.6.2's table). -/
def RewriteLevel.switches : RewriteLevel → Bool × Bool × Bool × Bool
  | .off => (false, false, false, false)
  | .iff => (true, false, false, false)
  | .on => (true, true, false, false)
  | .middle => (true, true, true, false)
  | .liberal => (true, true, true, true)

def RewriteLevel.set (v : RewriteLevel) (o : Options) : Options :=
  let (a, b, c, d) := v.switches
  let o := solve_by_sat.iffEq.set o a
  let o := solve_by_sat.rewrite.set o b
  let o := solve_by_sat.rewriteMiddle.set o c
  solve_by_sat.rewriteLiberal.set o d

/-- The rewriting switches in `o`, as they act: without `rewrite` the selections do not act, and with `rewriteLiberal`
the liberal selection is used whatever `rewriteMiddle` is. -/
def rewriteSwitches (o : Options) : Bool × Bool × Bool × Bool :=
  let (a, b, c, d) := (solve_by_sat.iffEq.get o, solve_by_sat.rewrite.get o, solve_by_sat.rewriteMiddle.get o,
    solve_by_sat.rewriteLiberal.get o)
  if !b then (a, false, false, false) else if d then (a, true, true, true) else (a, true, c, false)

/-- The value of `rewrite` whose switches `o` has, if any. -/
def rewriteLevelOf (o : Options) : Option RewriteLevel :=
  #[RewriteLevel.off, .iff, .on, .middle, .liberal].find? (·.switches == rewriteSwitches o)

/-- A list of names as the setting `inductionUsing` holds it (full names, separated by commas). -/
def usingText (ps : Array Name) : String := ",".intercalate (ps.toList.map toString)

/-- The names of the setting `inductionUsing`. -/
def usingNames (s : String) : Array Name :=
  if s.trimAscii.isEmpty then #[] else (s.splitOn ",").toArray.map fun x => x.trimAscii.toString.toName

def CasesLevel.set (v : CasesLevel) (o : Options) : Options :=
  match v with
  | .off => solve_by_sat.inductionUsing.set (solve_by_sat.induction.set (solve_by_sat.cases.set o false) false) ""
  | .on => solve_by_sat.inductionUsing.set (solve_by_sat.induction.set (solve_by_sat.cases.set o true) false) ""
  | .induction =>
    let o := solve_by_sat.induction.set (solve_by_sat.cases.set o true) true
    solve_by_sat.inductionUsing.set (solve_by_sat.inductionProofFields.set o true) ""
  | .using ps =>
    let o := solve_by_sat.induction.set (solve_by_sat.cases.set o true) true
    solve_by_sat.inductionUsing.set (solve_by_sat.inductionProofFields.set o true) (usingText ps)

/-- `(cases, induction, its proof fields, inductionUsing)` in `o`, as they act: without `induction` the last two do not
act; unset, the proof fields follow `induction` (M9_PLAN 6.14). -/
def casesSwitches (o : Options) : Bool × Bool × Bool × String :=
  let ind := solve_by_sat.induction.get o
  let pf := if o.contains `solve_by_sat.inductionProofFields then solve_by_sat.inductionProofFields.get o else ind
  if ind then (solve_by_sat.cases.get o, true, pf, usingText (usingNames (solve_by_sat.inductionUsing.get o)))
  else (solve_by_sat.cases.get o, false, false, "")

/-- The value of `cases` whose switches `o` has, if any. -/
def casesLevelOf (o : Options) : Option CasesLevel :=
  match casesSwitches o with
  | (false, false, _, _) => some .off
  | (true, false, _, _) => some .on
  | (true, true, true, u) => if u.isEmpty then some .induction else some (.using (usingNames u))
  | _ => none

def ClassicalLevel.switches : ClassicalLevel → Bool × Bool
  | .off => (false, false) | .byCases => (true, false) | .byContra => (false, true) | .on => (true, true)

def ClassicalLevel.set (v : ClassicalLevel) (o : Options) : Options :=
  solve_by_sat.byContra.set (solve_by_sat.byCases.set o v.switches.1) v.switches.2

def classicalSwitches (o : Options) : Bool × Bool := (solve_by_sat.byCases.get o, solve_by_sat.byContra.get o)

def ClassicalLevel.ofSwitches : Bool × Bool → ClassicalLevel
  | (false, false) => .off | (true, false) => .byCases | (false, true) => .byContra | (true, true) => .on

def classicalLevelOf (o : Options) : ClassicalLevel := .ofSwitches (classicalSwitches o)

/-- 10d-fix-2 (M10_PLAN 7.6.1): the constants tagged `@[solve_by_sat]` in scope, by name. -/
def taggedConstants : CoreM (Array Name) := do
  let ns ← labelled `solve_by_sat
  let ns := ns.foldl (fun acc n => if acc.contains n then acc else acc.push n) #[]
  return ns.qsort fun a b => a.toString < b.toString

/-- The arguments of a call. -/
structure Args where
  /-- The constants listed. -/
  H : Array Name := #[]
  /-- `only`: the tagged constants are not used (7.6.1). -/
  only : Bool := false
  nodes? : Option Nat := none
  maxNodes? : Option Nat := none
  timeout? : Option Nat := none
  rewrite? : Option RewriteLevel := none
  cases? : Option CasesLevel := none
  classical? : Option ClassicalLevel := none
  deriving Inhabited

/-- The options of the call: the options in scope, with the call's plain options and groups. Without the group
`classical`, the setting `solve_by_sat.classical` turns on `byCases` and `byContra` (M10_PLAN 2.7). -/
def Args.apply (a : Args) (o : Options) : Options := Id.run do
  let mut o := o
  if let some k := a.maxNodes? then o := solve_by_sat.maxNodes.set o k
  if let some s := a.timeout? then o := solve_by_sat.timeout.set o s
  match a.classical? with
  | some v => o := v.set o
  | none => if solve_by_sat.classical.get o then o := ClassicalLevel.on.set o
  if let some v := a.rewrite? then o := v.set o
  if let some v := a.cases? then o := v.set o
  return o

/-- 7.6.2: the second phase of `solve_by_sat!` raises `rewrite` from `true` to `middle` and `cases` from `true` to
`induction`; any other value (given in the call or in scope) is kept. With the raised groups, as text (empty: neither
is raised, and the phase would repeat the first). -/
def phase2 (o : Options) : Options × Array String := Id.run do
  let mut o := o
  let mut raised := #[]
  if rewriteLevelOf o == some .on then
    o := RewriteLevel.middle.set o
    raised := raised.push "rewrite := middle"
  if casesLevelOf o == some .on then
    o := CasesLevel.induction.set o
    raised := raised.push "cases := induction"
  return (o, raised)

/-- What a pinned call writes besides its constants and N (7.6.2): the groups whose value differs from what a pasted call
would get, and the settings no group expresses, as `set_option solve_by_sat.X v in` before the call. -/
structure Pinned where
  groups : Array String := #[]
  sets : Array (Name × DataValue) := #[]
  deriving BEq, Inhabited

/-- `DataValue` as `set_option` writes it. -/
def dataValueText : DataValue → String
  | .ofBool b => toString b
  | .ofString s => s.quote
  | .ofNat n => toString n
  | v => toString v

/-- M10_PLAN 2.8, 7.6.2: what the pinned call writes, against `pasted`, the options a pasted call gets without groups
(the options in scope, with `classical`'s setting): each group whose switches differ, when the proof uses what it adds or
when it turns something off (with `filter := false`, every group that differs). A group whose switches no value has is
written as `set_option` lines, one per switch that differs. -/
def pinnedOptions (R : Run) (t : Expr) (eff pasted : Options) (filter : Bool := true) : Pinned := Id.run do
  let used := t.getUsedConstants
  let ruleClauses := R.C.rules.map (·.clause)
  let usesRule := R.skel.any fun n => ruleClauses.contains n.clause
  let usesInduct := R.skel.any fun n => R.C.forest.clauses[n.clause]!.elim == some .induct
  let usesElim := R.skel.any fun n => match R.C.forest.clauses[n.clause]!.elim with
    | some .or | some .ex | some .falso => true | _ => false
  let usesEm := used.contains ``Classical.em
  let usesContra := used.contains ``Classical.byContradiction
  -- a switch on in `pasted` and off in `eff`
  let lower (es ps : List Bool) : Bool := (es.zip ps).any fun (x, y) => y && !x
  let mut p : Pinned := {}
  -- rewrite (a change of `iffEq` is always written, as before)
  let (e, q) := (rewriteSwitches eff, rewriteSwitches pasted)
  if e != q then
    let el := [e.1, e.2.1, e.2.2.1, e.2.2.2]
    let ql := [q.1, q.2.1, q.2.2.1, q.2.2.2]
    if !filter || usesRule || e.1 != q.1 || lower el ql then
      match rewriteLevelOf eff with
      | some v => p := { p with groups := p.groups.push s!"(rewrite := {v.text})" }
      | none =>
        for (n, x, y) in [(`solve_by_sat.iffEq, e.1, q.1), (`solve_by_sat.rewrite, e.2.1, q.2.1),
            (`solve_by_sat.rewriteMiddle, e.2.2.1, q.2.2.1), (`solve_by_sat.rewriteLiberal, e.2.2.2, q.2.2.2)] do
          if x != y then p := { p with sets := p.sets.push (n, .ofBool x) }
  -- cases
  let (e, q) := (casesSwitches eff, casesSwitches pasted)
  if e != q then
    let el := [e.1, e.2.1, e.2.2.1, !e.2.2.2.isEmpty]
    let ql := [q.1, q.2.1, q.2.2.1, !q.2.2.2.isEmpty]
    if !filter || usesElim || usesInduct || lower el ql then
      match casesLevelOf eff with
      | some v => p := { p with groups := p.groups.push s!"(cases := {v.text})" }
      | none =>
        if e.1 != q.1 then p := { p with sets := p.sets.push (`solve_by_sat.cases, .ofBool e.1) }
        if e.2.1 != q.2.1 then p := { p with sets := p.sets.push (`solve_by_sat.induction, .ofBool e.2.1) }
        if e.2.2.1 != q.2.2.1 then
          p := { p with sets := p.sets.push (`solve_by_sat.inductionProofFields, .ofBool e.2.2.1) }
        if e.2.2.2 != q.2.2.2 then
          p := { p with sets := p.sets.push (`solve_by_sat.inductionUsing, .ofString e.2.2.2) }
  -- classical: each switch that differs is kept when it is turned off, when the proof uses it, or without `filter`
  let (e, q) := (classicalSwitches eff, classicalSwitches pasted)
  let keep (x y uses : Bool) : Bool := if x != y && (!x || !filter || uses) then x else y
  let tgt := (keep e.1 q.1 usesEm, keep e.2 q.2 usesContra)
  if tgt != q then
    p := { p with groups := p.groups.push s!"(classical := {(ClassicalLevel.ofSwitches tgt).text})" }
  return p

/-- The text of a pinned call. 10d-fix-2 (M10_PLAN 7.6.4, decision 3): an empty list is left out; `(nodes := N)` is
always given, so the call is never bare. 7.6.1: `only` when tagged constants are in scope. -/
def pinnedCall (only : Bool) (H : Array Name) (N : Nat) (P : Pinned) : String :=
  let pre := String.join (P.sets.toList.map fun (n, v) => s!"set_option {n} {dataValueText v} in ")
  let list := if H.isEmpty then "" else s!" [{", ".intercalate (H.toList.map toString)}]"
  s!"{pre}solve_by_sat{if only then " only" else ""}{list} (nodes := {N}){String.join (P.groups.toList.map (" " ++ ·))}"

/-- How the last `exact` suggestion was made (for the tests): the pretty-printer setting whose text elaborated again
(such as `default`, or `default, expose_names`), preceded by the form of the term (`beta`, or `unreduced` for the
fallback) when beta-reduction changed it, or why it was left out. -/
initialize lastExactInfo : IO.Ref String ← IO.mkRef ""

/-- The `exact` suggestion for the proof `e` of the main goal, if its printed text, parsed again, elaborates in `s0` (the
state before the call). M10_PLAN 7.5, decision 2: the term is printed as core's `TryThis` prints it, in the goal's
context with its inaccessible names given the names `expose_names` gives them (`withExposedNames`), and each text is
tried as `exact …`, then as `(expose_names; exact …)`. The term is tried first beta-reduced (`Core.betaReduce`: a rule's
proof `(fun x y h => …) a b p` becomes its body), then, if no text of it elaborates, as it is. Each form is printed
with the default pretty-printer settings, then `pp.analyze`, then `pp.explicit`. `none` with the reason (the first
attempt's) when no text elaborates. -/
def exactSuggestion (e : Expr) (s0 : Tactic.SavedState) : TacticM (Except String String) := do
  let settings : List (String × (Options → Options)) :=
    [("default", id), ("pp.analyze", (pp.analyze.set · true)), ("pp.explicit", (pp.explicit.set · true))]
  let eb ← Core.betaReduce e
  -- the form is named only when beta-reduction changed the term
  let forms : List (String × Expr) := if eb == e then [("", e)] else [("beta", eb), ("unreduced", e)]
  let mut why : Array String := #[]
  for (form, t) in forms do
    let pre := if form.isEmpty then "" else form ++ ", "
    for (name, st) in settings do
      let txt? : Except String String ← withOptions (fun o => st (pp.mvars.set o false)) do
        try
          let stx ← liftMetaM <| withExposedNames <| PrettyPrinter.delab t
          let tac ← `(tactic| exact $stx)
          let f ← PrettyPrinter.ppTactic tac
          pure (.ok (f.pretty 100000))
        catch ex =>
          if ex.isInterrupt || ex.isRuntime then throw ex
          pure (.error (← ex.toMessageData.toString))
      let txt ← match txt? with
        | .ok t => pure t
        | .error m => do why := why.push s!"{pre}{name}: not printed ({m})"; continue
      for (cand, tag) in [(txt, s!"{pre}{name}"), (s!"(expose_names; {txt})", s!"{pre}{name}, expose_names")] do
        match Parser.runParserCategory (← getEnv) `tactic cand with
        | .error err => why := why.push s!"{tag}: does not parse ({err})"
        | .ok stx =>
          if ← Lean.Meta.Tactic.TryThis.isValidTactic s0 ⟨stx⟩ then
            lastExactInfo.set tag
            return .ok cand
          why := why.push s!"{tag}: does not elaborate"
  lastExactInfo.set s!"left out: {"; ".intercalate why.toList}"
  return .error (why[0]?.getD "no text")

syntax solveBySatNodes := "(" &"nodes" " := " num ")"
syntax solveBySatMaxNodes := "(" &"maxNodes" " := " num ")"
syntax solveBySatTimeout := "(" &"timeout" " := " num ")"
syntax solveBySatRewrite := "(" &"rewrite" " := " (&"false" <|> &"iff" <|> &"true" <|> &"middle" <|> &"liberal") ")"
syntax solveBySatCases := "(" &"cases" " := " (&"false" <|> &"true" <|> &"induction" <|> ("[" ident,* "]")) ")"
syntax solveBySatClassical := "(" &"classical" " := " (&"false" <|> &"byCases" <|> &"byContra" <|> &"true") ")"

/-- One option of a call (M10_PLAN 7.6.2). -/
syntax solveBySatOption := atomic(solveBySatNodes) <|> atomic(solveBySatMaxNodes) <|> atomic(solveBySatTimeout) <|>
  atomic(solveBySatRewrite) <|> atomic(solveBySatCases) <|> atomic(solveBySatClassical)

/-- The arguments of `solve_by_sat`, `solve_by_sat!`, `solve_by_sat_export` and `solve_by_sat_import`: `only` (7.6.1), the
list `[…]` (optional: left out, it is the empty list), then the options in any order (7.6.2). -/
syntax solveBySatArgs := (&" only")? (" [" ident,* "]")? (ppSpace solveBySatOption)*

register_option solve_by_sat.argsMutant : String := {
  defValue := ""
  descr := "solve_by_sat: testing only (10d-fix-2): `repeat` removes the error on an option given twice (the last one \
    is used)"
}

/-- The first atom of `stx` (a keyword or a value). -/
partial def firstAtom (stx : Syntax) : String :=
  match stx with
  | .atom _ v => v
  | .ident _ _ n _ => n.toString
  | .node _ _ args => args.foldl (fun acc a => if acc.isEmpty then firstAtom a else acc) ""
  | .missing => ""

/-- The nodes of the given kinds in `stx`, in order (not looking inside them). -/
partial def nodesOfKinds (ks : List SyntaxNodeKind) (stx : Syntax) : Array Syntax :=
  if ks.contains stx.getKind then #[stx] else stx.getArgs.foldl (fun acc a => acc ++ nodesOfKinds ks a) #[]

/-- Read the arguments. An option given twice is an error (7.6.2). -/
def parseArgs (stx : Syntax) : TacticM Args := do
  let only := !stx[0].isNone
  let H ← if stx[1].isNone then pure #[] else
    stx[1][1].getSepArgs.mapM fun h => realizeGlobalConstNoOverloadWithInfo h
  let kinds := [``solveBySatNodes, ``solveBySatMaxNodes, ``solveBySatTimeout, ``solveBySatRewrite, ``solveBySatCases,
    ``solveBySatClassical]
  let opts := nodesOfKinds kinds stx[2]
  let mut a : Args := { H, only }
  let mut seen : Array SyntaxNodeKind := #[]
  for o in opts do
    let k := o.getKind
    if seen.contains k && solve_by_sat.argsMutant.get (← getOptions) != "repeat" then
      throwErrorAt o "solve_by_sat: the option `{firstAtom o[1]}` is given twice"
    seen := seen.push k
    let v := o[3]
    let num := v.isNatLit?.getD 0
    let word := firstAtom v
    if k == ``solveBySatNodes then a := { a with nodes? := some num }
    else if k == ``solveBySatMaxNodes then a := { a with maxNodes? := some num }
    else if k == ``solveBySatTimeout then a := { a with timeout? := some num }
    else if k == ``solveBySatRewrite then
      a := { a with rewrite? := some (match word with
        | "false" => .off | "iff" => .iff | "true" => .on | "middle" => .middle | _ => .liberal) }
    else if k == ``solveBySatCases then
      if word == "[" then
        let ps ← (nodesOfKinds [identKind] v).mapM fun p => realizeGlobalConstNoOverloadWithInfo p
        a := { a with cases? := some (.using ps) }
      else
        a := { a with cases? := some (match word with
          | "false" => .off | "true" => .on | _ => .induction) }
    else
      a := { a with classical? := some (match word with
        | "false" => .off | "byCases" => .byCases | "byContra" => .byContra | _ => .on) }
  return a

/-- The suggestions of the last call that offered them (for the tests): the pinned call, then the `exact` term if it was
offered. -/
initialize lastSuggestions : IO.Ref (Array String) ← IO.mkRef #[]

/-- Run one call (`bang`: `solve_by_sat!`) on the main goal. -/
def evalCall (bang : Bool) (a : Args) (callStx : Syntax) : TacticM Unit := do
  let s0 ← saveState
  let scope ← getOptions
  let t0 ← IO.monoMsNow
  let P ← Progress.start
  try
    let g0 ← getMainGoal
    let g ← g0.revertAll
    let goal ← g.withContext do instantiateMVars (← g.getType)
    -- 7.6.1: the listed constants, then the tagged ones in scope (unless `only`), by name
    let inScope ← taggedConstants
    let tagged := if a.only then #[] else inScope.filter (!a.H.contains ·)
    let H := a.H ++ tagged
    let base := a.apply (← getOptions)
    -- 7.6.2: phase 2 raises `rewrite` from `true` to `middle` and `cases` from `true` to `induction`; when neither is
    -- `true`, it would repeat phase 1 and is not run
    let (base2, raised) := phase2 base
    let phases : Array (String × Options) :=
      if bang then
        if raised.isEmpty then #[(" (the call as given)", base)]
        else #[(" (the call as given)", base), (s!" (with {" and ".intercalate raised.toList})", base2)]
      else #[("", base)]
    let mut fails : Array String := #[]
    phaseStartEncodings.set #[]
    for h : i in [0:phases.size] do
      let (label, opts) := phases[i]
      -- 10d-fix (for the tests): the encodings running when the phase starts (M10_PLAN 7.5, decision 3.6)
      phaseStartEncodings.modify (·.push 0)
      let running ← encodingsRunning.get
      phaseStartEncodings.modify fun a => a.set! (a.size - 1) running
      let who := if bang then s!"solve_by_sat! phase {i + 1}{label}" else "solve_by_sat"
      if bang then P.line s!"solve_by_sat!: phase {i + 1}{label}"
      let tp ← if bang then IO.monoMsNow else pure t0
      let hb0 ← IO.getNumHeartbeats
      -- (the catch is in `MetaM`, as in milestone 9: `TacticM`'s would restore the state, and with it drop the messages
      -- logged before the error, such as `verbose`'s)
      let r? ← liftMetaM <| withOptions (fun _ => opts) <| g.withContext do
        try
          let R ← runPhase goal H a.nodes? P tp (tagged := tagged)
          match R.ended with
          | .proof .. => pure (Except.ok R)
          | _ => throwError (R.failure opts ++ (if P.on then "\n" ++ R.summary opts who else ""))
        catch e =>
          if e.isInterrupt || e.isRuntime then throw e
          logOutcome s!"# heartbeats {((← IO.getNumHeartbeats) - hb0) / 1000}"
          let m := (← e.toMessageData.toString).replace "\n" " "
          logOutcome (if (m.splitOn "no proof with at most").length > 1 then s!"noproof {a.nodes?.getD 0}" else s!"error {m.take 200}")
          -- a phase of `solve_by_sat!` that fails gives way to the next, unless the failure is a bug or the
          -- heartbeat limit (which the next phase would share)
          let fatal := (m.splitOn "solve_by_sat: internal").length > 1 || (m.splitOn "ran out of heartbeats").length > 1
          if bang && !fatal then pure (Except.error (← e.toMessageData.toString)) else throw e
      match r? with
      | .error msg => fails := fails.push s!"phase {i + 1}{label}: {msg}"
      | .ok R =>
        let .proof t N _ := R.ended | throwError "solve_by_sat: internal: a run without a proof"
        withOptions (fun _ => opts) <| g.withContext do
          unless ← isDefEq (← inferType t) goal do
            throwError "solve_by_sat: internal: the decoded term does not have the goal type"
        g.assign t
        replaceMainGoal []
        let found := if bang then some s!"solve_by_sat!: the proof was found in phase {i + 1}{label}" else none
        let summary := if P.on then some (R.summary opts who) else none
        let info := "\n".intercalate (found.toList ++ summary.toList)
        if solve_by_sat.suggest.get opts then
          withOptions (fun _ => opts) <| suggest R t N g0 s0 callStx (if info.isEmpty then none else some info) scope
            (H.filter (!R.C.taggedLeftOut.contains ·)) inScope
        else if !info.isEmpty then
          logInfo info
        return
    if phases.size == 1 && bang then
      throwError "solve_by_sat!: no proof in phase 1; phase 2 was not run, because the call's `rewrite` and `cases` are \
        not `true`, so it would repeat phase 1.\n{"\n".intercalate fails.toList}"
    throwError "solve_by_sat!: no proof in either phase.\n{"\n".intercalate fails.toList}"
  finally
    P.close
where
  /-- M10_PLAN 2.8: the suggestions, with the summary below them. -/
  suggest (R : Run) (t : Expr) (N : Nat) (g0 : MVarId) (s0 : Tactic.SavedState) (callStx : Syntax)
      (summary : Option String) (scope : Options) (H inScope : Array Name) : TacticM Unit := do
    let eff ← getOptions
    let used := t.getUsedConstants
    let Hused := H.filter used.contains
    -- what a pasted call gets without groups: the options in scope, with `classical`'s setting (7.6.2)
    let pasted := ({} : Args).apply scope
    let os := pinnedOptions R t eff pasted
    let osFull := pinnedOptions R t eff pasted (filter := false)
    -- 7.6.1: `only` when tagged constants are in scope, so that the pinned call uses exactly its list
    let only := !inScope.isEmpty
    -- the pinned call; when it has fewer constants or options than the call that found the proof, it is run at N (on
    -- its own thread, so that its heartbeats do not count against the declaration's); if it finds no proof, the call's
    -- own constants and options are given, whose CNF at N is the one solved
    let mut call := pinnedCall only Hused N os
    setStage "pinned"
    if Hused.size != H.size || os != osFull then
      let ok ← try
          -- the tactic, without its `set_option … in` lines (applied to the scope below)
          let .ok stx := Parser.runParserCategory (← getEnv) `tactic (pinnedCall only Hused N { os with sets := #[] })
            | pure false
          let a' ← parseArgs stx[1]
          let scope' := os.sets.foldl (fun o (n, v) => o.insert n v) scope
          let o' := solve_by_sat.verbose.set (solve_by_sat.feedback.set (a'.apply scope') false) false
          let goal ← instantiateMVars (← inferType t)
          let act ← withOptions (fun _ => o') <| Core.wrapAsync (fun _ => do
            let H' := if a'.only then a'.H else a'.H ++ inScope.filter (!a'.H.contains ·)
            let R' ← (runPhase goal H' (some N) { lines := ← IO.mkRef #[] } (← IO.monoMsNow)
              (tagged := H'.filter (!a'.H.contains ·))).run'
            return match R'.ended with | .proof .. => true | _ => false) (← readThe Core.Context).cancelTk?
          let tk ← BaseIO.asTask (prio := .dedicated) (act ()).toBaseIO
          match ← IO.wait tk with
          | .ok b => pure b
          | .error e => if e.isInterrupt then throw e else pure false
        catch e =>
          if e.isInterrupt then throw e
          pure false
      unless ok do call := pinnedCall only H N osFull
    lastSuggestions.set #[]
    setStage "exact"
    let e ← instantiateMVars (mkMVar g0)
    let ex ← g0.withContext <| exactSuggestion e s0
    let ex? := match ex with | .ok t => some t | .error _ => none
    -- M10_PLAN 7.5, decision 2.3: the summary says when the `exact` term is left out, and why
    let summary := match ex, summary with
      | .error why, some s => some (s ++ s!"\n  exact term left out: its printed text did not elaborate again ({why.take 160})")
      | _, s => s
    let mut sugg : Array Lean.Meta.Tactic.TryThis.Suggestion := #[{ suggestion := .string call }]
    if let some ex := ex? then sugg := sugg.push { suggestion := .string ex }
    lastSuggestions.set (#[call] ++ ex?.toArray)
    setStage "done"
    let footer : MessageData := match summary with
      | some s => m!"\n{s}"
      | none => .nil
    if sugg.size == 1 then
      Lean.Meta.Tactic.TryThis.addSuggestion callStx sugg[0]! (origSpan? := callStx) (footer := footer)
    else
      Lean.Meta.Tactic.TryThis.addSuggestions callStx sugg (origSpan? := callStx) (footer := footer)

/-- **Before you use it** (`README.md`, "Before you use it"): the tactic is resource-intensive. A call runs a SAT solver
as a separate program, can keep a processor core busy for its whole time limit (60 s by default) and use several
gigabytes of memory, and has no memory limit of its own. It is not meant to stay in a file: every elaboration runs the
search again, and an edit above the call restarts it, so once it has found a proof, replace the call with the `exact`
term that "Try this" offers. Calls in different declarations run at the same time and share the processor. A lemma
tagged `@[solve_by_sat]` goes into every call where the tag is in scope, whether that call needs it or not, and the SAT
problem grows quickly with the number of lemmas (roughly with its square, and more with rewriting): a few tags too many
slow every call in a file and can push calls past the time limit, and a global tag reaches every file that imports the
file; prefer `local` or `scoped` tags, remove tags no longer needed, and use `solve_by_sat only [...]` when a call needs
only its own lemmas. An edit stops everything a call started within about a second; but if Lean's server crashes or is
killed, a solver can keep running in the background until its own time limit (the call's time left plus 2 s; none
under `(timeout := 0)`): find it with `pgrep -a cadical` and stop it with `kill <pid>`.

`solve_by_sat only [h₁, …] (nodes := N) (maxNodes := k) (timeout := s) (rewrite := v) (cases := v) (classical := v)`
searches for a backward-chaining proof (SPEC §2) using the constants `hᵢ`, the constants tagged `@[solve_by_sat]` in
scope (not with `only`) and the local context, by reduction to SAT. Every argument is optional: the list may be left out
(it is then the empty list), and the options come in any order; giving one twice is an error.

**N search.** Without `(nodes := N)`, the tactic compiles the goal once, then encodes and solves at N = s(root) (the
least size the node bounds allow, or 1), s(root) + 1, …, up to `maxNodes`: the first N with a proof gives it, and the
proof is minimal (every smaller N was answered "no proof"). With `(nodes := N)`, it solves once, for a proof of at most
N nodes, not minimised. While it runs, it shows one line per N (in the editor; under `lake build`, on the standard
error stream), and when it ends, a summary: each N tried, its CNF size, its time and its answer. On success it offers
"Try this": the pinned call (the constants the proof uses, with `only` when tags are in scope, `(nodes := k)`, the
groups it needed) and the proof term as `exact …`. It stops at the time limit, stops everything it started within about
a second when the elaboration is cancelled (an edit of the file), says how to raise the heartbeat limit when it runs out,
and ends with the N and the stage when an error happens while solving (writing the problem, starting the solver,
reading its answer).

**The two limits** (M10_PLAN 7.2). `timeout` bounds the whole call. `maxHeartbeats` bounds the work done inside Lean:
reading the goal, reading the solver's answer and building the proof term. With a time limit, building the SAT problems
does not count against `maxHeartbeats` (the time limit bounds it); with `(timeout := 0)` it does.

**Run it compiled.** The tactic runs as native code in the editor, under `lake build` and with `lake lean FILE`; a bare
`lake env lean FILE` runs it in Lean's interpreter, about 50 times slower. `README.md` is the user's guide.

The options (M10_PLAN 7.6.2):

| option | values | default | what each value turns on |
| --- | --- | --- | --- |
| `nodes` | a number | the search | one SAT problem for "at most N nodes" |
| `maxNodes` | a number | 10 | the end of the search |
| `timeout` | seconds | 60 | 0: no limit |
| `rewrite` | `false`, `iff`, `true`, `middle`, `liberal` | `true` | `iff`: `↔` lemmas also as equations; `true`: also rewriting with equations, strict selection; `middle`: the middle selection; `liberal`: rewriting at every position |
| `cases` | `false`, `true`, `induction`, `[p₁, …]` | `true` | `true`: `∨`, `∃` and `False` in hypotheses; `induction`: also case analysis and induction on data, with proof fields; `[p₁, …]`: also induction with those principles |
| `classical` | `false`, `byCases`, `byContra`, `true` | `false` | `byCases`: case splits on a proposition; `byContra`: proof by contradiction; `true`: both |

The values of `rewrite` and `cases` go from least to most, each turning on what the ones before it do. A group given in
the call sets its switches; one not given leaves them as the settings in scope have them.

**Settings** (`set_option solve_by_sat.X v`, `README.md`, "Settings for advanced use"): `maxNodes`, `timeout`, and the
single switches the groups set (`iffEq`, `rewrite`, `rewriteMiddle`, `rewriteLiberal`, `cases`, `induction`,
`inductionUsing`, `inductionProofFields`, `byCases`, `byContra`), `classical` (turns on `byCases` and `byContra` unless the
call gives the group), `eqTrans`, `rewriteSymbols`, `rewriteTrim`, `feedback`, `suggest`, `verbose`, `nodeBounds`,
`exclusivePairs` (`refinements := false` turns both off).

**Classical moves:** `byCases` and `byContra` make proofs classical: a proof that uses either depends on
`Classical.choice`. Everything else is constructive; the defaults add at most the axiom `propext`. Settings named
`…Mutant`, `inductionRaw`, `rewriteMiddleVersion`, `checkBounds` and `outcomeLog` are for testing only. See also
`solve_by_sat!`, `solve_by_sat_export` and `solve_by_sat_import`. -/
syntax (name := solveBySat) "solve_by_sat" solveBySatArgs : tactic

/-- **Before you use it** (`README.md`, "Before you use it"): like `solve_by_sat`, the tactic is resource-intensive, and
`solve_by_sat!` can take twice the time: each phase has the full time limit. A call runs a SAT solver
as a separate program, can keep a processor core busy for its whole time limit (60 s by default) and use several
gigabytes of memory, and has no memory limit of its own. It is not meant to stay in a file: every elaboration runs the
search again, and an edit above the call restarts it, so once it has found a proof, replace the call with the `exact`
term that "Try this" offers. Calls in different declarations run at the same time and share the processor. A lemma
tagged `@[solve_by_sat]` goes into every call where the tag is in scope, whether that call needs it or not, and the SAT
problem grows quickly with the number of lemmas (roughly with its square, and more with rewriting): a few tags too many
slow every call in a file and can push calls past the time limit, and a global tag reaches every file that imports the
file; prefer `local` or `scoped` tags, remove tags no longer needed, and use `solve_by_sat only [...]` when a call needs
only its own lemmas. An edit stops everything a call started within about a second; but if Lean's server crashes or is
killed, a solver can keep running in the background until its own time limit (the call's time left plus 2 s; none
under `(timeout := 0)`): find it with `pgrep -a cadical` and stop it with `kill <pid>`.

`solve_by_sat! only [h₁, …] (options…)` takes the arguments of `solve_by_sat` and runs in two phases (M10_PLAN 2.6, 7.6.2):

1. the call as given (the defaults, and N search unless `(nodes := N)` is given);
2. if that finds no proof, the same call with `rewrite` raised from `true` to `middle` and `cases` from `true` to
   `induction`.

Any other value given in the call is kept in both phases; when neither group is `true`, phase 2 would repeat phase 1 and
is not run. Each phase has the full time limit (`timeout`). The messages name the phase that found the proof, or say why
each phase failed. Classical moves are not included: `(classical := …)` adds them to both phases. -/
syntax (name := solveBySatBang) "solve_by_sat!" solveBySatArgs : tactic

@[tactic solveBySat, incremental] def evalSolveBySat : Tactic := fun stx => do
  evalCall false (← parseArgs stx[1]) stx

@[tactic solveBySatBang, incremental] def evalSolveBySatBang : Tactic := fun stx => do
  evalCall true (← parseArgs stx[1]) stx

/-! ### Exporting the SAT problem, and checking a solution (10d-fix-2, M10_PLAN 7.6.3) -/

/-- The package's version, written in an exported problem (the `version` of `lakefile.lean`; `Test/M10Export.lean`
checks that they agree). -/
def packageVersion : String := "1.0.0"

register_option solve_by_sat.importMutant : String := {
  defValue := ""
  descr := "solve_by_sat: testing only (10d-fix-2): `check` removes `solve_by_sat_import`'s check of the assignment \
    against every clause"
}

/-- A 64-bit FNV-1a hash of `s`'s bytes from byte `start` (the fingerprint of an exported problem's clause lines). -/
def fnv1a64 (s : String) (start : Nat := 0) : UInt64 := Id.run do
  let bs := s.toUTF8
  let mut h : UInt64 := 0xcbf29ce484222325
  for i in [start:bs.size] do
    h := (h ^^^ bs[i]!.toUInt64) * 0x100000001b3
  return h

/-- A 64-bit number as 16 hexadecimal digits. -/
def hex64 (x : UInt64) : String :=
  let d := Nat.toDigits 16 x.toNat
  String.ofList (List.replicate (16 - d.length) '0' ++ d)

/-- The options that make the SAT problem, as `name=value` (an exported problem's header). -/
def problemOptions (o : Options) : String :=
  let bs := [solve_by_sat.iffEq, solve_by_sat.rewrite, solve_by_sat.eqTrans, solve_by_sat.rewriteTrim,
    solve_by_sat.rewriteMiddle, solve_by_sat.rewriteLiberal, solve_by_sat.cases, solve_by_sat.induction,
    solve_by_sat.byCases, solve_by_sat.byContra, solve_by_sat.nodeBounds, solve_by_sat.exclusivePairs,
    solve_by_sat.refinements].map fun x => s!"{x.name.componentsRev.head!}={x.get o}"
  let pf := s!"inductionProofFields={(compileOptionsOf o).proofFields}"
  let ss := [solve_by_sat.rewriteSymbols, solve_by_sat.inductionUsing].map fun x =>
    s!"{x.name.componentsRev.head!}={x.get o}"
  " ".intercalate (bs ++ [pf] ++ ss)

/-- The SAT problem of a call at `N` (the export and the import build it as the main tactic does): the compiled forest and
the encoding with its DIMACS text, or `none` when the node bounds exclude every proof of at most N nodes. -/
def buildProblem (who : String) (goal : Expr) (H tagged : Array Name) (N : Nat) :
    MetaM (Compiled × Option (Encoding × String)) := do
  let opts ← getOptions
  let t0 ← IO.monoMsNow
  let timeout := solve_by_sat.timeout.get opts
  let deadline? := if timeout == 0 then none else some (t0 + 1000 * timeout)
  let C ← compile goal H (compileOptionsOf opts) (tolerant := tagged)
  let C := if solve_by_sat.forgetTypes.get opts then { C with forest := C.forest.forgetTypes } else C
  for n in C.notes do
    if (← n.toString).startsWith "solve_by_sat: the tagged constant" then logInfo n
  if N == 0 then return (C, none)
  match ← encodeTask C.forest N (encodeOptionsOf opts) deadline? (← readThe Core.Context).cancelTk? with
  | .ok (E, d) => return (C, if E.info.earlyExit then none else some (E, d))
  | .error true => throwCancelled
  | .error false =>
    throwError "{who}: the time limit of {timeout} s was reached while building the SAT problem at N = {N}; allow \
      more time with `(timeout := s)` (0: no limit)"

/-- The arguments of an export or an import: the goal (closed), the constants (listed, then tagged), N. -/
def problemArgs (who : String) (a : Args) : TacticM (Expr × Array Name × Array Name × Nat) := do
  let some N := a.nodes? | throwError "{who}: `(nodes := N)` is required"
  -- the goal's type with the context reverted, read without changing the proof state (the export leaves the goal)
  let goal ← withoutModifyingState do
    let g ← (← getMainGoal).revertAll
    g.withContext do instantiateMVars (← g.getType)
  let inScope ← taggedConstants
  let tagged := if a.only then #[] else inScope.filter (!a.H.contains ·)
  return (goal, a.H ++ tagged, tagged, N)

/-- **Before you use it** (`README.md`, "Before you use it"): the tactic is resource-intensive. A call runs a SAT solver
as a separate program, can keep a processor core busy for its whole time limit (60 s by default) and use several
gigabytes of memory, and has no memory limit of its own. It is not meant to stay in a file: every elaboration runs the
search again, and an edit above the call restarts it, so once it has found a proof, replace the call with the `exact`
term that "Try this" offers. Calls in different declarations run at the same time and share the processor. A lemma
tagged `@[solve_by_sat]` goes into every call where the tag is in scope, whether that call needs it or not, and the SAT
problem grows quickly with the number of lemmas (roughly with its square, and more with rewriting): a few tags too many
slow every call in a file and can push calls past the time limit, and a global tag reaches every file that imports the
file; prefer `local` or `scoped` tags, remove tags no longer needed, and use `solve_by_sat only [...]` when a call needs
only its own lemmas. An edit stops everything a call started within about a second; but if Lean's server crashes or is
killed, a solver can keep running in the background until its own time limit (the call's time left plus 2 s; none
under `(timeout := 0)`): find it with `pgrep -a cadical` and stop it with `kill <pid>`.

`solve_by_sat_export "path" only […] (nodes := N) (options…)` (M10_PLAN 7.6.3) takes the arguments of `solve_by_sat`,
with `(nodes := N)` required. It writes the call's SAT problem at N to the file in DIMACS format, with comment lines
first (the package's version, N, the options, the lemmas, the counts and a fingerprint of the clause lines: a 64-bit
FNV-1a hash), reports the counts and the file's size, and **leaves the goal as it was**: go on with other tactics, or
`sorry`. When the node bounds exclude every proof of at most N nodes, it writes nothing and says so. The path is relative
to the directory Lean runs in (the project's root under `lake build`, `lake lean` and the editor); an existing file is
overwritten; the file takes about 22 MB per million clauses. Solve it with any SAT solver (`cadical goal.cnf >
goal.sol`), then use `solve_by_sat_import`. -/
syntax (name := solveBySatExport) "solve_by_sat_export " str solveBySatArgs : tactic

/-- **Before you use it** (`README.md`, "Before you use it"): the tactic is resource-intensive. A call runs a SAT solver
as a separate program, can keep a processor core busy for its whole time limit (60 s by default) and use several
gigabytes of memory, and has no memory limit of its own. It is not meant to stay in a file: every elaboration runs the
search again, and an edit above the call restarts it, so once it has found a proof, replace the call with the `exact`
term that "Try this" offers. Calls in different declarations run at the same time and share the processor. A lemma
tagged `@[solve_by_sat]` goes into every call where the tag is in scope, whether that call needs it or not, and the SAT
problem grows quickly with the number of lemmas (roughly with its square, and more with rewriting): a few tags too many
slow every call in a file and can push calls past the time limit, and a global tag reaches every file that imports the
file; prefer `local` or `scoped` tags, remove tags no longer needed, and use `solve_by_sat only [...]` when a call needs
only its own lemmas. An edit stops everything a call started within about a second; but if Lean's server crashes or is
killed, a solver can keep running in the background until its own time limit (the call's time left plus 2 s; none
under `(timeout := 0)`): find it with `pgrep -a cadical` and stop it with `kill <pid>`.

`solve_by_sat_import "path" only […] (nodes := N) (options…)` (M10_PLAN 7.6.3), with the arguments of the export, builds
the same SAT problem again (the encoding is deterministic) and reads a SAT solver's output from the file, in the format
of the SAT competitions (`s SATISFIABLE`, then `v` lines) or as a bare list of literals. It checks the assignment
against every clause: if a clause is not satisfied, or a variable is missing, it stops with a message that the
assignment does not satisfy the SAT problem built from this call, and lists what could differ (the lemmas, the tags in
scope, N, the options, the package's version). Otherwise it builds the proof as `solve_by_sat` does, the kernel checks
it, and "Try this" offers the `exact` term and the pinned `solve_by_sat` call. `s UNSATISFIABLE` gives "the solver
reports that no proof with at most N nodes exists in the class", an answer the tactic cannot check. -/
syntax (name := solveBySatImport) "solve_by_sat_import " str solveBySatArgs : tactic

@[tactic solveBySatExport] def evalSolveBySatExport : Tactic := fun stx => do
  let who := "solve_by_sat_export"
  let some path := stx[1].isStrLit? | throwUnsupportedSyntax
  let a ← parseArgs stx[2]
  let (goal, H, tagged, N) ← problemArgs who a
  let opts := a.apply (← getOptions)
  let (C, p?) ← withOptions (fun _ => opts) <| buildProblem who goal H tagged N
  let some (E, d) := p? |
    logInfo m!"{who}: no proof with at most {N} nodes exists in the class (the node bounds exclude every proof); \
      nothing was written"
  let body := (d.splitOn "\n").drop 1  -- the clause lines, after `p cnf`
  let clauseText := "\n".intercalate body
  let fp := hex64 (fnv1a64 clauseText)
  let Hs := H.filter (!C.taggedLeftOut.contains ·)
  let header := String.join [
    "c solve_by_sat_export: the SAT problem of one call (M10_PLAN 7.6.3)\n",
    s!"c version {packageVersion}\n",
    s!"c N {N}\n",
    s!"c options {problemOptions opts}\n",
    s!"c lemmas {", ".intercalate (Hs.toList.map toString)}\n",
    s!"c tagged {", ".intercalate ((tagged.filter Hs.contains).toList.map toString)}\n",
    s!"c variables {E.cnf.nVars} clauses {E.cnf.clauses.size}\n",
    s!"c fingerprint {fp} (FNV-1a, 64 bits, of the clause lines)\n"]
  let text := header ++ d
  IO.FS.writeFile path text
  let mb := text.utf8ByteSize
  logInfo m!"{who}: wrote {path}: N = {N}, {fmtCount E.cnf.nVars} variables, {fmtCount E.cnf.clauses.size} clauses, \
    {mb / 1000000}.{(mb % 1000000) / 100000} MB; fingerprint {fp}. The goal is unchanged."

/-- Read a SAT solver's output: `some (literals)`, or `none` for `s UNSATISFIABLE`. -/
def readAssignment (text : String) : Except String (Option (Array Int)) := do
  let mut lits : Array Int := #[]
  let mut sawS := false
  for line in text.splitOn "\n" do
    let l := line.trimAscii.toString
    if l.isEmpty || l.startsWith "c" then continue
    if l.startsWith "s " then
      if l == "s UNSATISFIABLE" then return none
      if l != "s SATISFIABLE" then throw s!"unexpected status line: {l}"
      sawS := true
      continue
    let body := if l.startsWith "v" then (l.drop 1).toString else l
    for tok in (body.replace "\t" " ").splitOn " " do
      if tok.isEmpty then continue
      let some x := tok.toInt? | throw s!"not a literal: {tok}"
      if x != 0 then lits := lits.push x
  if !sawS && lits.isEmpty then throw "no assignment found"
  return some lits

@[tactic solveBySatImport] def evalSolveBySatImport : Tactic := fun stx => do
  let who := "solve_by_sat_import"
  let some path := stx[1].isStrLit? | throwUnsupportedSyntax
  let s0 ← saveState
  let a ← parseArgs stx[2]
  let g0 ← getMainGoal
  let (goal, H, tagged, N) ← problemArgs who a
  let g ← g0.revertAll
  let scope ← getOptions
  let opts := a.apply scope
  let differ := s!"What could differ from the export: the lemmas, the tags in scope, N, the options, the package's \
    version (this one is {packageVersion})."
  let text ← try IO.FS.readFile path catch e => throwError "{who}: cannot read {path}: {e.toMessageData}"
  let lits ← match readAssignment text with
    | .ok (some l) => pure l
    | .ok none => throwError "{who}: the solver reports that no proof with at most {N} nodes exists in the class \
        (s UNSATISFIABLE in {path}). The tactic cannot check that answer."
    | .error e => throwError "{who}: {path}: {e}"
  let (C, p?) ← withOptions (fun _ => opts) <| buildProblem who goal H tagged N
  let some (E, _) := p? | throwError "{who}: no proof with at most {N} nodes exists in the class (the node bounds \
    exclude every proof), so no assignment can be used"
  -- the assignment: every variable once, none beyond the problem's
  let n := E.cnf.nVars
  let mut model := Array.replicate (n + 1) false
  let mut seen := Array.replicate (n + 1) false
  for x in lits do
    let v := x.natAbs
    if v > n then
      throwError "{who}: the assignment in {path} does not satisfy the SAT problem built from this call: it gives \
        variable {v}, and the problem has {n} variables. {differ}"
    model := model.set! v (x > 0)
    seen := seen.set! v true
  if let some v := (List.range n).find? (fun i => !seen[i + 1]!) then
    throwError "{who}: the assignment in {path} does not satisfy the SAT problem built from this call: variable \
      {v + 1} of {n} is missing. {differ}"
  unless solve_by_sat.importMutant.get scope == "check" do
    if let some i := (List.range E.cnf.clauses.size).find? (fun i => !E.cnf.clauses[i]!.any fun l =>
        if l > 0 then model[l.natAbs]! else !model[l.natAbs]!) then
      throwError "{who}: the assignment in {path} does not satisfy the SAT problem built from this call: clause \
        {i + 1} of {E.cnf.clauses.size} is not satisfied. {differ}"
  let t ← withOptions (fun _ => opts) <| g.withContext do
    let t ← decode C E model
    unless ← isDefEq (← inferType t) goal do
      throwError "solve_by_sat: internal: the decoded term does not have the goal type"
    pure t
  g.assign t
  replaceMainGoal []
  -- "Try this": the `exact` term, then the pinned main call (with the groups that differ, unfiltered)
  let sk := match readSkeleton C.forest E.vars model with | .ok sk => sk | .error _ => #[]
  let R : Run := { C, bound := none, search := false, compileMs := 0, ended := .proof t N false, totalMs := 0,
                   skel := sk, tagged }
  let used := t.getUsedConstants
  let inScope ← taggedConstants
  let os := pinnedOptions R t opts (({} : Args).apply scope) (filter := false)
  let call := pinnedCall (!inScope.isEmpty) (H.filter used.contains) N os
  let e ← instantiateMVars (mkMVar g0)
  let ex ← g0.withContext <| exactSuggestion e s0
  let mut sugg : Array Lean.Meta.Tactic.TryThis.Suggestion := #[]
  if let .ok ex := ex then sugg := sugg.push { suggestion := .string ex }
  sugg := sugg.push { suggestion := .string call }
  lastSuggestions.set (sugg.map fun s => match s.suggestion with | .string x => x | _ => "")
  let footer := m!"\n{who}: the assignment satisfies every clause of the SAT problem (N = {N}, {fmtCount n} \
    variables, {fmtCount E.cnf.clauses.size} clauses); proof with {sk.size} nodes"
  Lean.Meta.Tactic.TryThis.addSuggestions stx sugg (origSpan? := stx) (footer := footer)

end SolveBySat
