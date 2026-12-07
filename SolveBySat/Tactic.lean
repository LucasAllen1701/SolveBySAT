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
    on by default (M9_PLAN 6.14); also `(iffEq := b)` in the tactic call"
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
    type at which an equation occurs; on by default (M9_PLAN 6.14), with the strict selection; also \
    `(rewrite := b)` in the tactic call"
}

register_option solve_by_sat.eqTrans : Bool := {
  defValue := ({} : CompileOptions).eqTrans
  descr := "solve_by_sat: with solve_by_sat.rewrite, the equality core includes `Eq.trans` \
    (M9_PLAN 3.1); also `(eqTrans := false)` in the tactic call"
}

register_option solve_by_sat.rewriteSymbols : String := {
  defValue := ""
  descr := "solve_by_sat: with solve_by_sat.rewrite, the source symbols (constants, separated by \
    commas) in place of the automatic choice (M9_PLAN 3.1); empty: automatic; also \
    `(rewriteSymbols := [c₁, …])` in the tactic call"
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
    matching side is a variable can be used; more rules, a larger CNF; also `(rewriteLiberal := true)` \
    in the tactic call"
}

register_option solve_by_sat.rewriteMiddle : Bool := {
  defValue := ({} : CompileOptions).rewriteMiddle
  descr := "solve_by_sat: with solve_by_sat.rewrite, the middle variant of selection (M9_DESIGN 6.5, \
    M9_PLAN 6.7): strict selection plus the spines from each term of interest down to every node an \
    equation could rewrite there (a clause variable, or any node when an equation's side is a variable), \
    so an equation whose matching side is a variable can be used, with fewer rules than \
    solve_by_sat.rewriteLiberal; with rewriteLiberal also on, the liberal variant is used; also \
    `(rewriteMiddle := true)` in the tactic call"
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
    children resume the goal with the case hypotheses; on by default (M9_PLAN 6.14); also `(cases := b)` in the \
    tactic call"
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
    introduced again; an instance binder (its type a class) never gets one (M9_PLAN 6.14); off by default; also \
    `(induction := true)` in the tactic call"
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
    it; empty by default; also `(inductionUsing := [p₁, …])` in the tactic call"
}

register_option solve_by_sat.inductionProofFields : Bool := {
  defValue := false
  descr := "solve_by_sat: milestone 9c-2 (M9_PLAN 6.10), meaningful only with `induction`: the candidate test also \
    accepts types whose constructor fields are data or propositions (`Fin`, `Subtype`, `Vector`); a propositional \
    field becomes a case hypothesis of its case child. Unset (the default), it follows solve_by_sat.induction \
    (M9_PLAN 6.14); set (by set_option, -D or `(inductionProofFields := b)` in the tactic call), it is its value"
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
    `Classical.choice`). Also `(byCases := true)` in the tactic call"
}

register_option solve_by_sat.byContra : Bool := {
  defValue := ({} : CompileOptions).byContra
  descr := "solve_by_sat: milestone 9b-2 (M9_PLAN 6.12, 6.13), proof by contradiction: every proposition goal T other \
    than `False` may be proved by `Classical.byContradiction` from `False` with the hypothesis `¬T`, whose use \
    resumes T. Proofs that use it are classical (they depend on `Classical.choice`). Also `(byContra := true)` in \
    the tactic call"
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

/-- Default node bound when `(nodes := N)` is omitted. -/
def defaultNodes : Nat := 8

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
  let E := encode C.forest N (if solve_by_sat.refinements.get opts then base else base.allOff)
  -- R1's early exit: no proof has at most N nodes, so nothing was encoded or solved
  if E.info.earlyExit then
    if solve_by_sat.verbose.get opts then
      logInfo m!"solve_by_sat: early exit (node bounds): {match E.info.rootSize with
        | some k => s!"every proof has at least {k} nodes, more than N = {N}"
        | none => "no proof tree exists at any N"}"
    throwError "solve_by_sat: no proof with at most {N} nodes exists in the class"
  match ← runSolver E.cnf with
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
        let E' := encode C.forest (least - 1) enc
        if E'.info.earlyExit then break
        match ← runSolver E'.cnf with
        | .unsat => break
        | .sat m' =>
          match readSkeleton C.forest E'.vars m' with
          | .ok sk => least := min (least - 1) sk.size
          | .error _ => least := least - 1
      logOutcome s!"proof least {least}"
    return t

syntax solveBySatNodes := "(" &"nodes" " := " num ")"
syntax solveBySatIffEq := "(" &"iffEq" " := " (&"true" <|> &"false") ")"
syntax solveBySatRewrite := "(" &"rewrite" " := " (&"true" <|> &"false") ")"
syntax solveBySatEqTrans := "(" &"eqTrans" " := " (&"true" <|> &"false") ")"
syntax solveBySatRewriteSymbols := "(" &"rewriteSymbols" " := " "[" ident,* "]" ")"
syntax solveBySatRewriteLiberal := "(" &"rewriteLiberal" " := " (&"true" <|> &"false") ")"
syntax solveBySatRewriteMiddle := "(" &"rewriteMiddle" " := " (&"true" <|> &"false") ")"
syntax solveBySatCases := "(" &"cases" " := " (&"true" <|> &"false") ")"
syntax solveBySatInduction := "(" &"induction" " := " (&"true" <|> &"false") ")"
syntax solveBySatInductionUsing := "(" &"inductionUsing" " := " "[" ident,* "]" ")"
syntax solveBySatInductionProofFields := "(" &"inductionProofFields" " := " (&"true" <|> &"false") ")"
syntax solveBySatByCases := "(" &"byCases" " := " (&"true" <|> &"false") ")"
syntax solveBySatByContra := "(" &"byContra" " := " (&"true" <|> &"false") ")"

/-- `solve_by_sat [h₁, …] (nodes := N) (iffEq := b) (rewrite := b) (eqTrans := b) (rewriteSymbols := [c₁, …])
(rewriteLiberal := b) (rewriteMiddle := b) (cases := b) (induction := b) (inductionUsing := [p₁, …])
(inductionProofFields := b) (byCases := b) (byContra := b)` searches for a backward-chaining proof of at most `N`
nodes (SPEC §2) using the constants `hᵢ` and the local context, by reduction to SAT. Every argument is optional, and
they come in this order. Each `(name := v)` sets the option `solve_by_sat.name` for this call; the options can also be
set with `set_option`.

The options and their defaults (M9_PLAN 6.14):

| option | default | what it does |
| --- | --- | --- |
| `nodes` | 8 | the largest proof searched for (call argument only) |
| `iffEq` | on | `↔` heads also give the equations `L = R` and `R = L` (`propext`) (M9_PLAN 2.1) |
| `rewrite` | on | equality rules made per use, strict selection (M9_PLAN 3.1) |
| `eqTrans` | on | with `rewrite`, `Eq.trans` in the equality core |
| `rewriteSymbols` | automatic | with `rewrite`, the source symbols |
| `rewriteTrim` | on | with `rewrite`, rules another clause covers are left out (option only) (M9_PLAN 6.3) |
| `rewriteLiberal` | off | with `rewrite`, the liberal selection (M9_DESIGN 6.5) |
| `rewriteMiddle` | off | with `rewrite`, the middle selection (M9_PLAN 6.7) |
| `cases` | on | `Or.elim`, `Exists.elim`, `False.elim` on `∨`, `∃`, `False` heads (M9_PLAN 5.1) |
| `induction` | off | induction or case analysis on data binders, never on an instance binder (M9_PLAN 6.8, 6.14) |
| `inductionUsing` | empty | with `induction`, listed induction principles (M9_PLAN 6.10) |
| `inductionProofFields` | follows `induction` | with `induction`, types with proof fields (M9_PLAN 6.10, 6.14) |
| `byCases` | off | case splits `p ∨ ¬p` by `Classical.em` (M9_PLAN 6.12) |
| `byContra` | off | proof by contradiction, `Classical.byContradiction` (M9_PLAN 6.12, 6.13) |
| `nodeBounds`, `exclusivePairs` | on | milestone 8's refinements R1 and R2 (options only; `refinements := false` turns both off) |
| `verbose` | off | report the forest, the CNF and the proof (option only) |

**Classical options:** `byCases` and `byContra` make proofs classical: a proof that uses either depends on
`Classical.choice`. Every other option is constructive; the defaults add at most the axiom `propext` (from `iffEq`
and the rewriting rules). Options named `…Mutant`, `inductionRaw`, `rewriteMiddleVersion`, `checkBounds` and
`outcomeLog` are for testing only. -/
syntax (name := solveBySat) "solve_by_sat" " [" ident,* "]" (ppSpace atomic(solveBySatNodes))?
  (ppSpace atomic(solveBySatIffEq))? (ppSpace atomic(solveBySatRewrite))? (ppSpace atomic(solveBySatEqTrans))?
  (ppSpace atomic(solveBySatRewriteSymbols))? (ppSpace atomic(solveBySatRewriteLiberal))?
  (ppSpace atomic(solveBySatRewriteMiddle))? (ppSpace atomic(solveBySatCases))? (ppSpace atomic(solveBySatInduction))?
  (ppSpace atomic(solveBySatInductionUsing))? (ppSpace atomic(solveBySatInductionProofFields))?
  (ppSpace atomic(solveBySatByCases))? (ppSpace solveBySatByContra)? : tactic

elab_rules : tactic
  | `(tactic| solve_by_sat [$hs,*] $[$cfg]? $[$ie]? $[$rw]? $[$et]? $[$rs]? $[$rl]? $[$rm]? $[$cs]? $[$ind]? $[$iu]? $[$ipf]? $[$bcs]? $[$bct]?) => do
    let N ← match cfg with
      | some c => match c with
        | `(solveBySatNodes| (nodes := $k)) => pure k.getNat
        | _ => throwUnsupportedSyntax
      | none => pure defaultNodes
    -- a value `(&"true" <|> &"false")` is a node of kind `token.true` / `token.false`
    let boolOf := fun (s : Syntax) => s[3].getKind == `token.true || s[3][0].getAtomVal == "true"
    let iffEq? : Option Bool := ie.map (boolOf ·.raw)
    let rewrite? : Option Bool := rw.map (boolOf ·.raw)
    let eqTrans? : Option Bool := et.map (boolOf ·.raw)
    let liberal? : Option Bool := rl.map (boolOf ·.raw)
    let middle? : Option Bool := rm.map (boolOf ·.raw)
    let cases? : Option Bool := cs.map (boolOf ·.raw)
    let induction? : Option Bool := ind.map (boolOf ·.raw)
    let proofFields? : Option Bool := ipf.map (boolOf ·.raw)
    let byCases? : Option Bool := bcs.map (boolOf ·.raw)
    let byContra? : Option Bool := bct.map (boolOf ·.raw)
    let using? : Option String ← match iu with
      | some s => match s with
        | `(solveBySatInductionUsing| (inductionUsing := [$ps,*])) => do
          let ns ← ps.getElems.mapM fun c => realizeGlobalConstNoOverloadWithInfo c
          pure (some (",".intercalate (ns.toList.map toString)))
        | _ => throwUnsupportedSyntax
      | none => pure none
    let syms? : Option String ← match rs with
      | some s => match s with
        | `(solveBySatRewriteSymbols| (rewriteSymbols := [$cs,*])) => do
          let ns ← cs.getElems.mapM fun c => realizeGlobalConstNoOverloadWithInfo c
          pure (some (",".intercalate (ns.toList.map toString)))
        | _ => throwUnsupportedSyntax
      | none => pure none
    let H ← hs.getElems.mapM fun h => realizeGlobalConstNoOverloadWithInfo h
    withOptions (fun o =>
      let o := match iffEq? with | some b => solve_by_sat.iffEq.set o b | none => o
      let o := match rewrite? with | some b => solve_by_sat.rewrite.set o b | none => o
      let o := match eqTrans? with | some b => solve_by_sat.eqTrans.set o b | none => o
      let o := match liberal? with | some b => solve_by_sat.rewriteLiberal.set o b | none => o
      let o := match middle? with | some b => solve_by_sat.rewriteMiddle.set o b | none => o
      let o := match cases? with | some b => solve_by_sat.cases.set o b | none => o
      let o := match induction? with | some b => solve_by_sat.induction.set o b | none => o
      let o := match proofFields? with | some b => solve_by_sat.inductionProofFields.set o b | none => o
      let o := match byCases? with | some b => solve_by_sat.byCases.set o b | none => o
      let o := match byContra? with | some b => solve_by_sat.byContra.set o b | none => o
      let o := match using? with | some v => solve_by_sat.inductionUsing.set o v | none => o
      match syms? with | some v => solve_by_sat.rewriteSymbols.set o v | none => o) <|
    liftMetaTactic fun g => do
      let g ← g.revertAll
      g.withContext do
        let goal ← instantiateMVars (← g.getType)
        let hb0 ← IO.getNumHeartbeats
        let t ← try solveCore goal H N
          catch e => do
            logOutcome s!"# heartbeats {((← IO.getNumHeartbeats) - hb0) / 1000}"
            let m := (← e.toMessageData.toString).replace "\n" " "
            logOutcome (if (m.splitOn "no proof with at most").length > 1 then s!"noproof {N}" else s!"error {m.take 200}")
            throw e
        unless ← isDefEq (← inferType t) goal do
          throwError "solve_by_sat: internal: the decoded term does not have the goal type"
        g.assign t
        return []

end SolveBySat
