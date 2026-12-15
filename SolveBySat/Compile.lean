/-
SolveBySat.Compile: from a closed Lean goal and a list of constants to a clause forest
(SPEC §4), with the rejection messages of §4.5.

Milestones 2 and 3: `∀`, `→`, atoms, connectives in targets (built-in clauses) and heads
(splitting), and binders inside terms (`lam`/`pi`, needed for the opaque atom of `∃`).
Milestone 4: universe parameters of constants in `H` are level variables. Data constants
are milestone 5; until then they are rejected with a message naming the milestone.
Milestone 9a-1 (M9_PLAN 2.1): with `CompileOptions.iffEq`, every `↔` head on any split path
also gives the paths `L = R` (`propext`) and `R = L` (`Eq.symm` of it).
Milestone 9a-2 (M9_PLAN 3.1, amendment 6.1): with `CompileOptions.rewrite`, equality rules made per
use (substitution, congruence and the equality core) are added as clauses; see `addRules`.
-/
import Lean
import SolveBySat.Forest

namespace SolveBySat

open Lean Meta

/-! ## Preprocessing (SPEC §4.1) -/

register_option solve_by_sat.checkTemplates : Bool := {
  defValue := false
  descr := "solve_by_sat (testing only): assert that every type template is built from a type \
    that preprocessing leaves unchanged (EVAL_PLAN §10.7)"
}

/-- Remove every `mdata` node (the templates ignore metadata). -/
def stripMData (e : Expr) : MetaM Expr :=
  Core.transform e (pre := fun x => match x with
    | .mdata _ y => return .visit y
    | _ => return .continue)

/-- Definitions unfolded by preprocessing, and nothing else. -/
def unfoldedConsts : List Name := [``Not, ``Ne, ``GE.ge, ``GT.gt]

/-- Instantiate metavariables, inline `let`, strip metadata, β-reduce, unfold `Not`, `Ne`,
`GE.ge`, `GT.gt` (when fully applied), and normalise universe levels (`Level.normalize`:
`max` arguments sorted, subsumed terms absorbed, `succ` pushed inside `max`). No `whnf`,
no other unfolding. -/
def preprocess (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  let e ← zetaReduce e
  let e ← Core.transform e (pre := fun e => do
    match e with
    | .mdata _ x => return .visit x
    | _ =>
      let f := e.getAppFn
      if let .const c ls := f then
        if unfoldedConsts.contains c then
          let info ← getConstInfoDefn c
          let arity := info.type.getForallBinderNames.length
          if e.getAppNumArgs ≥ arity then
            let v ← instantiateValueLevelParams (.defnInfo info) ls
            return .visit (v.beta e.getAppArgs)
      return .continue)
  let e ← Core.betaReduce e
  return e.replaceLevel fun l => some l.normalize

/-! ## Template decomposition, shared with the decoder -/

inductive Piece where
  | expr (e : Expr)
  | level (l : Level)

/-- The symbol and children of a rigid template node (SPEC §4.4 table). For an atom
(`atom := true`), an eigenvariable head is wrapped in `app` even without arguments. A
binder `fun x : τ => b` / `∀ x : τ, b` has children `τ` and `b`, with `b`'s bound variable
loose. The decoder navigates instantiated expressions with the same function, so template
paths and expression positions agree by construction. -/
def decompose (e : Expr) (atom : Bool := false) : Except String (String × Array Piece) :=
  let e := e.consumeMData
  let f := e.getAppFn.consumeMData
  let args := e.getAppArgs.map Piece.expr
  match f with
  | .const c ls => .ok (s!"c:{c}", ls.toArray.map Piece.level ++ args)
  | .fvar _ =>
    if atom || !args.isEmpty then .ok ("app", #[Piece.expr f] ++ args)
    else .error "a variable is not a rigid term"
  | .sort l => if args.isEmpty then .ok ("sort", #[.level l]) else .error "ill-formed application of a sort"
  | .lit (.natVal n) => .ok (s!"lit:{n}", args)
  | .lit (.strVal s) => .ok (s!"lit:{s.quote}", args)
  | .proj S i x => .ok (s!"proj:{S}:{i}", #[Piece.expr x] ++ args)
  | .lam _ d b _ => if args.isEmpty then .ok ("lam", #[.expr d, .expr b]) else .error "a β-redex"
  | .forallE _ d b _ => if args.isEmpty then .ok ("pi", #[.expr d, .expr b]) else .error "ill-formed application of a ∀"
  | .letE .. => .error "a let inside a term"
  | .mvar _ => .error "a metavariable"
  | .bvar _ => .error "a loose bound variable"
  | .app .. | .mdata .. => .error "internal: unexpected application head"

/-! ## Compiled forest with the information the decoder needs -/

/-- How one binder of a goal position or clause is used, in binder order. -/
inductive BinderUse where
  /-- An eigenvariable or clause variable, by static name. -/
  | static (name : String)
  /-- A local hypothesis of a goal position (it gives one clause per split path). -/
  | hyp
  /-- A premise of a clause: its index among the clause's premises. -/
  | prem (k : Nat)
  deriving Inhabited, Repr, BEq

/-- Head splitting (SPEC §4.2): which component of an `∧` / `↔` head a clause uses. With
`iffEq` (M9_PLAN 2.1), an `↔` head `L ↔ R` also gives the head `L = R` (`propEq`) and the
head `R = L` (`propEqSymm`), each an `Eq` atom at type `Prop` that ends its path. -/
inductive Split where
  | left | right | mp | mpr | propEq | propEqSymm
  deriving Inhabited, Repr, BEq

def Split.suffix : Split → String
  | .left => "left" | .right => "right" | .mp => "mp" | .mpr => "mpr"
  | .propEq => "propext" | .propEqSymm => "propext_symm"

/-- Options of the compiler. The defaults are M9_PLAN 6.14's (decision 2): `iffEq`, `rewrite` (strict selection, with
`eqTrans` and `rewriteTrim`) and `cases` on; `rewriteLiberal`, `rewriteMiddle`, `induction`, `byCases` and `byContra`
off; `inductionUsing` empty; `inductionProofFields` follows `induction` unless set (`proofFields`). This default is
constructive: the only axiom it adds is `propext`. With `iffEq`, `rewrite` and `cases` off the forest is exactly
milestone 8's. -/
structure CompileOptions where
  /-- M9_PLAN 2.1: `↔` heads also give the equations `L = R` and `R = L` between propositions. -/
  iffEq : Bool := true
  /-- Mutation check of M9_PLAN 2.2 (testing only): the recipes of the two `iffEq` paths are
  swapped, so the decoder builds `L = R` for the path whose head is `R = L` and conversely. -/
  iffEqMutant : Bool := false
  /-- M9_PLAN 3.1: equality rules made per use, selected on rewriting paths (`addRules`). -/
  rewrite : Bool := true
  /-- M9_PLAN 3.1: the equality core includes `Eq.trans` (only with `rewrite`). -/
  eqTrans : Bool := true
  /-- M9_PLAN 3.1: the source symbols, in place of the automatic choice (only with `rewrite`). -/
  rewriteSymbols : Option (Array Name) := none
  /-- Mutation checks of M9_PLAN 3.2 (testing only): rules also at positions that are not term
  positions (`Ineligible`, for the static motive check); each rule's proof taken from a rule of the
  same kind, symbol and position in another context (`Context`). -/
  rewriteIneligibleMutant : Bool := false
  rewriteContextMutant : Bool := false
  /-- The liberal variant of selection (M9_DESIGN 6.5): every liberal candidate built. The selection
  mutation of M9_PLAN 3.2, and from 9a-4 a user option (M9_PLAN 6.3, decision 3), off by default. -/
  rewriteLiberal : Bool := false
  /-- Mutation check of M9_PLAN 6.7, step 1 (testing only): the fix to the liberal variant reverted, so
  candidates whose context has a loose bound variable are made again (`Rules.select`'s `fixMutant`). -/
  rewriteLiberalFixMutant : Bool := false
  /-- 9a-5 (M9_PLAN 6.7, M9_DESIGN 6.5): the middle variant of selection, off by default: strict selection plus
  the spines down to every endpoint (`Rules.select`'s `middle`). With `rewriteLiberal` also on, the liberal
  variant is used. -/
  rewriteMiddle : Bool := false
  /-- 9a-5 (testing only): the version `rewriteMiddle` uses; `none` is `Rules.Middle.chosen`. -/
  rewriteMiddleVersion : Option Rules.Middle := none
  /-- 9a-5 (testing only): a mutation of the middle variant's conditions (`Rules.select`'s `middleMutant`). -/
  rewriteMiddleMutant : String := ""
  /-- M9_PLAN 6.3 (9a-4): with `rewrite`, generated rules that another kept clause duplicates or covers
  are left out (`Rules.trim`); every proof stays, at the same N. On by default since 9a-4 accepted it (as
  milestone 8 did for its exact reductions); meaningful only with `rewrite`. -/
  rewriteTrim : Bool := true
  /-- M9_PLAN 5.1 (9b): elimination clauses `Or.elim`, `Exists.elim` and `False.elim`, whose case children
  resume the goal (family 1 of M9_DESIGN 4). On by default (M9_PLAN 6.14). -/
  cases : Bool := true
  /-- M9_PLAN 6.8, 6.9 (9c): one rule per candidate data binder (structural induction for a recursive type, case
  analysis otherwise), whose case children re-enter the goal with the binder substituted (family 2 of
  M9_DESIGN 5). Off by default. -/
  induction : Bool := false
  /-- 9c (testing only): the raw `T.rec` / `T.casesOn` in place of a registered eliminator (M9_DESIGN 5.4). -/
  inductionRaw : Bool := false
  /-- 9c mutation check (testing only): each induction hypothesis states the goal at the binder itself, not at
  its field. -/
  ihMutant : Bool := false
  /-- 9c-2 (M9_PLAN 6.10): listed induction principles, each tried on every candidate binder whose type unifies
  with its motive's domain (only with `induction`). A principle that fails the shape test is rejected with a
  reason. Default empty. -/
  inductionUsing : Array Name := #[]
  /-- 9c-2 (M9_PLAN 6.10): the candidate test also accepts types whose constructor fields are data or
  propositions; a propositional field becomes a case hypothesis of its case child (only with `induction`).
  `none`, the default, follows `induction` (M9_PLAN 6.14, decision 2); `some b` sets it. See `proofFields`. -/
  inductionProofFields : Option Bool := none
  /-- 9c-2 mutation checks of M9_PLAN 6.10 (testing only): `ihPrem` (an induction hypothesis without its premises
  `Qᵢ`), `dropField` (the case hypotheses from proof fields left out), `wrongField` (a case hypothesis compiled
  with its fields rotated by one), `params` (a listed principle's parameters unified with the type of the first
  candidate binder of the goal position with the same type, not with its own binder's). 6.11: `noPreprocess` (the
  case hypotheses, and a listed principle's induction hypotheses, compiled without SPEC 4.1's preprocessing). -/
  inductionUsingMutant : String := ""
  /-- 9b-2 (M9_PLAN 6.12, 6.13): case splits on a proposition. Each candidate p (an atom template of the forest with
  no clause variable, `Forest.emCandidates`) gets the clause `p ∨ ¬p` (proof `Classical.em p`) in its scope, and its
  `Or.elim` elimination clause, whether or not `cases` is on. Makes proofs classical. Off by default. -/
  byCases : Bool := false
  /-- 9b-2 (M9_PLAN 6.12, fix B of 6.13): proof by contradiction. Each proposition position g whose target is not
  `False` gets the built-in rule `Classical.byContradiction` with the premise `¬tgt(g) → False`, whose hypothesis
  resumes g. Makes proofs classical. Off by default. -/
  byContra : Bool := false
  /-- 9b-2 mutation check (testing only): the decoder's excluded middle on `¬p` in place of `p`. -/
  emMutant : Bool := false
  deriving Inhabited, Repr

/-- M9_PLAN 6.14, decision 2: `inductionProofFields` if set, else `induction`. -/
def CompileOptions.proofFields (o : CompileOptions) : Bool := o.inductionProofFields.getD o.induction

/-- How the decoder builds the proof of a clause's head from the proof of its statement. -/
inductive Step where
  /-- Open the next binders as metavariables. -/
  | binders (uses : Array BinderUse)
  | andLeft
  | andRight
  /-- `Iff.mp`; the extra premise has index `k`. -/
  | iffMp (k : Nat)
  | iffMpr (k : Nat)
  /-- M9_PLAN 2.1: `propext : (L ↔ R) → L = R`. -/
  | propEq
  /-- M9_PLAN 2.1: `Eq.symm (propext _) : R = L`. -/
  | propEqSymm
  deriving Inhabited, Repr, BEq

inductive Builtin where
  | andIntro | orInl | orInr | existsIntro | iffIntro | trueIntro
  /-- 9b-2: `Classical.byContradiction`, the contradiction rule of its goal position (premise `¬tgt → False`). -/
  | byContra
  deriving Inhabited, Repr, BEq

inductive ClauseOrigin where
  | global (c : Name)
  /-- Binder `idx` of goal position `goal`. -/
  | localHyp (goal : Nat) (idx : Nat)
  /-- A connective rule of the goal position the clause is local to. -/
  | builtin (k : Builtin)
  /-- 9a-2: equality rule `k` of `Compiled.rules`. -/
  | rule (k : Nat)
  /-- 9b: a case hypothesis of case position `case`: the case child's free variable `idx` (after the
  eigenvariable of `Exists.elim`). -/
  | caseHyp (case : Nat) (idx : Nat)
  /-- 9b: the clause `False.elim`. -/
  | falseElim
  /-- 9c: an induction clause on binder `idx` of goal position `goal`, with the eliminator `elim`. -/
  | induct (goal : Nat) (idx : Nat) (elim : Name)
  /-- 9c: an induction hypothesis of re-entry position `case`: the re-entry child's minor binder `idx`. -/
  | indHyp (case : Nat) (idx : Nat)
  /-- 9c-2: a case hypothesis of re-entry position `case` (a minor premise's proposition without the motive, or a
  proof field): the re-entry child's minor binder `idx`. -/
  | minorHyp (case : Nat) (idx : Nat)
  /-- 9b-2: the excluded-middle clause of candidate `k` (`Compiled.ems`). -/
  | em (k : Nat)
  deriving Inhabited, Repr

structure GoalInfo where
  binders : Array BinderUse := #[]
  deriving Inhabited, Repr

structure ClauseInfo where
  origin : ClauseOrigin := .global .anonymous
  steps : Array Step := #[]
  /-- Static names of the level variables, in the constant's universe-parameter order. -/
  levelVars : Array String := #[]
  /-- A data clause (SPEC §6.9): its node builds a value. -/
  isData : Bool := false
  deriving Inhabited, Repr

/-- 9a-2: an equality rule as built (M9_PLAN 3.1). Its statement and proof are closed but for the
universe parameters `levelParams`; for a rule local to the root, both are abstracted over the root's
binders (all of them, in order), which the decoder applies to the root node's free variables. -/
structure RuleInfo where
  key : Rules.Key
  name : String
  clause : Nat
  stmt : Expr
  proof : Expr
  levelParams : List Name := []
  rootLocal : Bool := false
  /-- 8a's position (substitution and congruence). -/
  pos8a : Nat := 0
  deriving Inhabited

/-- 9b-2: an excluded-middle clause as built: the candidate `p` (an expression in the context where it was
compiled), its free variables and their static names (the decoder replaces each by its value at the clause's
introducer), its scope and its clause. -/
structure EmInfo where
  p : Expr
  fvars : Array Expr := #[]
  names : Array String := #[]
  scope : Forest.EmScope := .global
  clause : Nat := 0
  template : Term := default
  /-- The universe parameters of `p` that are level variables of the forest (a case position's copies of a
  constant's universe variables); the decoder gives them fresh level metavariables. -/
  levelParams : Array Name := #[]
  deriving Inhabited

/-- 9a-2: what the selection found and what was built (M9_PLAN 3.3's records). -/
structure RuleStats where
  sources : Nat := 0
  symbols : Array String := #[]
  /-- Liberal candidates not in the strict selection (substitution and congruence keys). -/
  liberalExtra : Array Rules.Key := #[]
  broken : Nat := 0
  noRow : Nat := 0
  /-- Rules dropped: by the static motive check, or because their statement could not be compiled. -/
  dropped : Array (String × String) := #[]
  /-- The term positions of the forest's symbols (for 8a's numbering of the keys above). -/
  sigs : Rules.Sigs := {}
  /-- Every liberal candidate (substitution and congruence keys), strict ones included. -/
  liberal : Array Rules.Key := #[]
  /-- 9a-4 (`rewriteTrim`): the rules left out, as (name, key, reason, the covering clause's name). -/
  trimmed : Array (String × Rules.Key × Rules.TrimReason × String) := #[]
  /-- 9a-4: rules some clause matches in shape but that are kept, as (rule, clause, failing condition). -/
  trimSkipped : Array (String × String × String) := #[]
  /-- 9a-5: the keys the selection made (substitution and congruence, before building and trimming), and the
  middle variant's version when it was used. -/
  selected : Array Rules.Key := #[]
  middle : Option Rules.Middle := none
  deriving Inhabited

structure Compiled where
  forest : Forest
  goalInfo : Array GoalInfo
  clauseInfo : Array ClauseInfo
  /-- A closed representative expression for each ground template term that has one. -/
  groundExprs : Std.HashMap Term Expr
  /-- The preprocessed goal type. -/
  goalType : Expr
  /-- Root hypotheses (or split components of them) that gave no clause, with the reason. -/
  notes : Array MessageData := #[]
  /-- The options it was compiled with. -/
  opts : CompileOptions := {}
  /-- 9a-2: the equality rules (clause origin `.rule k`). -/
  rules : Array RuleInfo := #[]
  ruleStats : RuleStats := {}
  /-- 9b: the case hypotheses (and elimination clauses) left out, with the reason. -/
  casesLeftOut : Array (String × String) := #[]
  /-- 9c: the data binders that got no rule, and the induction hypotheses left out, with the reason. -/
  inductLeftOut : Array (String × String) := #[]
  /-- 9c-2: the listed principles the shape test rejected, with the reason. -/
  principlesRejected : Array (Name × String) := #[]
  /-- 9c-2: the rules left out because a rule kept before them covers them, as (rule, covering rule). -/
  inductCovered : Array (String × String) := #[]
  /-- 9b-2: the excluded-middle clauses, the candidates left out (with the reason), and the contradiction rules as
  `(g, k_g, F_g, ¬tgt(g))`. -/
  ems : Array EmInfo := #[]
  emLeftOut : Array (String × String) := #[]
  contras : Array (Nat × Nat × Nat × Nat) := #[]
  /-- 10d-fix-2 (M10_PLAN 7.6.1): the tagged constants the compiler rejected, left out (their notes are in `notes`). -/
  taggedLeftOut : Array Name := #[]

/-- M9_PLAN 2.1: is a clause one of the `iffEq` paths (its last split is `propEq` or
`propEqSymm`)? -/
def ClauseInfo.isIffEq (ci : ClauseInfo) : Bool :=
  ci.steps.any fun s => s == .propEq || s == .propEqSymm

/-- The number of `iffEq` (`propext`) paths compiled: from constants of `H`, and from local
hypotheses. -/
def Compiled.iffEqCounts (C : Compiled) : Nat × Nat :=
  C.clauseInfo.foldl (init := (0, 0)) fun (g, l) ci =>
    if !ci.isIffEq then (g, l) else match ci.origin with
      | .global _ => (g + 1, l)
      | .localHyp .. => (g, l + 1)
      | _ => (g, l)

/-! ## Compilation -/

inductive FVKind where
  | eig (name : String)
  | cvar (name : String)
  | proof
  /-- A variable bound inside a term, opened at binder depth `level`. -/
  | bound (level : Nat)

structure CState where
  goals : Array GoalPos := #[]
  clauses : Array Clause := #[]
  goalInfo : Array GoalInfo := #[]
  clauseInfo : Array ClauseInfo := #[]
  kinds : Std.HashMap FVarId FVKind := {}
  varTypes : Array (String × Option Term) := #[]
  groundTypes : Std.HashMap Term (Option Term) := {}
  groundOrder : Array Term := #[]
  groundExprs : Std.HashMap Term Expr := {}
  /-- Types of the rigid positions of the atom being compiled. -/
  posTypes : Array (Array Nat × Option Term) := #[]
  /-- Number of term binders currently open (for de Bruijn indices). -/
  depth : Nat := 0
  counter : Nat := 0
  notes : Array MessageData := #[]
  /-- Universe parameters of the constant being compiled → level variables. -/
  levelMap : Std.HashMap Name String := {}
  levelVars : Array String := #[]
  /-- Head symbols of the data clauses, if data positions are being created (pass 2 of
  `compile`); `none` in pass 1, which only finds the data clauses. -/
  dataKeys : Option (Std.HashSet (String × Nat)) := none
  /-- Head symbols of the data clauses compiled so far. -/
  dataHeads : Array (String × Nat) := #[]
  opts : CompileOptions := {}
  /-- 9a-2 (only with `rewrite`): the atom being compiled, every rigid node of every atom with its
  local context (by atom and template path), the term positions of each symbol, and the root's
  local context and binders. -/
  curLoc : Option Rules.Loc := none
  nodes : Std.HashMap (Rules.Loc × Array Nat) (Expr × LocalContext × LocalInstances) := {}
  /-- The universe parameters' level variables at each recorded atom (a constant of H's). -/
  atomLevels : Std.HashMap Rules.Loc (Std.HashMap Name String) := {}
  sigs : Rules.Sigs := {}
  rootCtx : Option (LocalContext × LocalInstances × Array Expr) := none
  rules : Array RuleInfo := #[]
  ruleStats : RuleStats := {}
  /-- 9b: the case positions, the root's eigenvariables (not copied in a case frame, fix 1 of M9_PLAN
  6.5), the kind of elimination the last compiled head allows, and what was left out. -/
  cases : Array CasePos := #[]
  rootEigs : Array String := #[]
  elimHint : Option ElimKind := none
  casesLeftOut : Array (String × String) := #[]
  /-- 9c: what got no rule or was left out. -/
  inductLeftOut : Array (String × String) := #[]
  /-- 9c-2: the listed principles that passed the shape test, with their type's name, and what was left out by
  the cover check. -/
  principles : Array (Name × Name) := #[]
  inductCovered : Array (String × String) := #[]
  /-- 9b-2 (only with `byCases`): the expression of each target and head template, first occurrence, in its local
  context, with the kinds of its free variables (`none` if one is not a static variable: a hypothesis in a proof
  term), and the excluded-middle clauses made. -/
  atomRec : Std.HashMap Term
    (Expr × LocalContext × LocalInstances × Option (Array (FVarId × FVKind)) × Std.HashMap Name String) := {}
  ems : Array EmInfo := #[]
  emLeftOut : Array (String × String) := #[]

abbrev CompileM := StateRefT CState MetaM

def compileError {α} (msg : MessageData) : CompileM α :=
  throwError m!"solve_by_sat: {msg}"

def freshStatic (n : Name) : CompileM String := do
  let k := (← get).counter
  modify fun s => { s with counter := k + 1 }
  return s!"{n.eraseMacroScopes}#{k}"

def kindOf (f : FVarId) : CompileM (Option FVKind) := return (← get).kinds[f]?

def setKind (x : Expr) (k : FVKind) : CompileM Unit :=
  modify fun s => { s with kinds := s.kinds.insert x.fvarId! k }

def compileLevel : Level → CompileM Term
  | .zero => return .const "lvl:zero"
  | .succ l => return .app "lvl:succ" #[← compileLevel l]
  | .max a b => return .app "lvl:max" #[← compileLevel a, ← compileLevel b]
  | .imax a b => return .app "lvl:imax" #[← compileLevel a, ← compileLevel b]
  | .param p => do
    if let some v := (← get).levelMap[p]? then return .var v
    return .const s!"lvl:param:{p}"
  | .mvar _ => compileError "universe metavariable in a statement"

/-- Type templates (used by the static typing filter of 6.8). Binders become `pi`/`lam`
with de Bruijn `bvar:i` leaves, so closed types compare up to binder names. Anything that
cannot be compiled (including a type that mentions a variable bound inside a term) gives
`none`: unknown type, the candidate is kept. -/
partial def compileType (ty : Expr) : CompileM (Option Term) := do
  -- EVAL_PLAN §10.7 decision 2 (testing only): every type a template is built from must be
  -- unchanged by preprocessing, so that it compares syntactically with the preprocessed terms
  if solve_by_sat.checkTemplates.get (← getOptions) then
    let p ← preprocess ty
    let s ← stripMData ty
    if p != s then
      throwError "solve_by_sat: internal: a type template is built from a type that preprocessing \
        changes: {ty} ⇒ {p}"
  try some <$> go ty catch _ => return none
where
  go (e : Expr) : CompileM Term := do
    let e := e.consumeMData
    if !e.hasLooseBVars then
      if ← isProof e then return .const Term.proofSym
    match e with
    | .bvar i => return .const (Term.bvarSym i)
    | .fvar f => match ← kindOf f with
      | some (.eig n) | some (.cvar n) => return .var n
      | _ => throwError "a variable that is not static"
    | .forallE _ d b _ => return .app "pi" #[← go d, ← go b]
    | .lam _ d b _ => return .app "lam" #[← go d, ← go b]
    | _ =>
      match decompose e with
      | .error msg => throwError msg
      | .ok (sym, pieces) =>
        let args ← pieces.mapM fun
          | .level l => compileLevel l
          | .expr x => go x
        return .app sym args

/-- Record the type template of a compiled template node: per position if non-ground,
per term (with a closed representative when there is one) if ground. The inferred type is
preprocessed (SPEC §4.1) before it becomes a template, like every other type: otherwise it
would not compare syntactically with the preprocessed terms (EVAL_PLAN §10.7). -/
def recordNode (t : Term) (e : Expr) (path : Array Nat) : CompileM Unit := do
  if t.isGround then
    unless (← get).groundTypes.contains t do
      let ty ← compileType (← preprocess (← inferType e))
      modify fun s => { s with groundTypes := s.groundTypes.insert t ty, groundOrder := s.groundOrder.push t }
    unless e.hasFVar || (← get).groundExprs.contains t do
      modify fun s => { s with groundExprs := s.groundExprs.insert t e }
  else
    let ty ← compileType (← preprocess (← inferType e))
    modify fun s => { s with posTypes := s.posTypes.push (path, ty) }

/-! ### 9a-2: term positions and occurrences -/

/-- 8a's eligibility (M8_PLAN §2.3, amendment 4.1 decision 3; formerly `M8.eligible` in
`Test/M8Rules.lean`, which now calls this): is position `i` of the telescope `xs` eligible (its binder
is explicit, its value is a term: its type is not a sort other than `Prop`, not a class, not a
proposition; no later binder's type mentions it), and is it a `Prop` position? -/
def rewriteEligible (xs : Array Expr) (i : Nat) : MetaM (Option Bool) := do
  let x := xs[i]!
  let d ← x.fvarId!.getDecl
  unless d.binderInfo.isExplicit do return none
  let t ← instantiateMVars d.type
  let propPos := t.isProp
  unless propPos do
    if (← whnfR t).isSort then return none          -- a type
    if (← isClass? t).isSome then return none       -- an instance
    if ← isProp t then return none                  -- a proof
  for y in xs[i+1:] do                              -- another argument's type depends on it
    if (← inferType y).containsFVar x.fvarId! then return none
  return some propPos

/-- The term positions of a rigid node `e` with `nPieces` template arguments (M9_PLAN 3.1): the
positions of its symbol's type (read without reduction, as in 8a) that are eligible and that the
result type does not mention. A symbol whose type ends in a sort other than `Prop`, or in a
proposition (a proof), has none, as in 8a. -/
def computeSig (e : Expr) (nPieces : Nat) : MetaM Rules.Sig := do
  let f := e.getAppFn.consumeMData
  let nargs := e.getAppNumArgs
  let offset := nPieces - nargs
  let ty ← match f with
    | .const c _ => pure (← getConstVal c).type
    | _ => inferType f
  forallTelescope ty fun xs r => do
    let r ← instantiateMVars r
    let kindOk ← if r.isProp then pure true else if r.isSort then pure false else pure !(← isProp r)
    let mut mask := Array.replicate nPieces false
    let mut mm := Array.replicate nPieces false
    if kindOk then
      for i in [0:min xs.size nargs] do
        if (← rewriteEligible xs i).isSome && !r.containsFVar xs[i]!.fvarId! then
          mask := mask.set! (offset + i) true
        else
          mm := mm.set! (offset + i) true
    return { mask, offset, mutantMask := mm }

/-- Record a rigid node of the atom being compiled (only with `rewrite`): its expression and local
context, and its symbol's term positions. -/
def recordOcc (t : Term) (e : Expr) (path : Array Nat) : CompileM Unit := do
  let s ← get
  unless s.opts.rewrite do return
  let some loc := s.curLoc | return
  let some k := Rules.sigKey t | return
  let lctx ← getLCtx
  let linst ← getLocalInstances
  modify fun s => { s with nodes := s.nodes.insert (loc, path) (e, lctx, linst) }
  unless (← get).sigs.contains k do
    let sig ← try computeSig e t.args.size catch _ => pure { mask := Array.replicate t.args.size false, offset := 0 }
    modify fun s => { s with sigs := s.sigs.insert k sig }

/-- Compile an argument term of an atom (SPEC §4.4). Binders inside the term are opened
as local declarations (so types can be inferred) and their variables become `bvar:i`. -/
partial def compileTerm (e : Expr) (path : Array Nat) : CompileM Term := do
  let e := e.consumeMData
  if ← isProof e then return .const Term.proofSym
  if let .fvar f := e then
    match ← kindOf f with
    | some (.eig n) | some (.cvar n) => return .var n
    | some (.bound lvl) => return .const (Term.bvarSym ((← get).depth - lvl - 1))
    | _ => compileError m!"unexpected free variable {e}"
  if let .fvar f := e.getAppFn.consumeMData then
    match ← kindOf f with
    | some (.cvar n) =>
      compileError m!"the clause variable {n} is applied to arguments in {e}: not first order"
    | some (.bound _) =>
      compileError m!"a bound variable is applied to arguments in {e}: not first order"
    | _ => pure ()
  let t ← match e with
    | .lam n d b bi | .forallE n d b bi =>
      let dT ← compileTerm d (path.push 0)
      let bT ← withLocalDecl n bi d fun x => do
        let lvl := (← get).depth
        setKind x (.bound lvl)
        modify fun s => { s with depth := lvl + 1 }
        try compileTerm (b.instantiate1 x) (path.push 1)
        finally modify fun s => { s with depth := lvl }
      pure (Term.app (if e.isLambda then "lam" else "pi") #[dT, bT])
    | _ =>
      match decompose e with
      | .error msg => compileError m!"unsupported term {e}: {msg}"
      | .ok (sym, pieces) =>
        let mut args := #[]
        for h : i in [0:pieces.size] do
          args := args.push (← match pieces[i] with
            | .level l => compileLevel l
            | .expr x => compileTerm x (path.push i))
        pure (Term.app sym args)
  recordNode t e path
  recordOcc t e path
  return t

/-- Compile a proposition as an opaque atom (SPEC §2.1, and amendment 1 of milestone 3:
every target and head, connective or not, is an atom with a constant or eigenvariable
head). Returns the template and the type templates of its rigid positions. -/
def compileAtom (R : Expr) (what : String) (loc : Option Rules.Loc := none) :
    CompileM (Term × Array (Array Nat × Option Term)) := do
  let R := R.consumeMData
  let savedLoc := (← get).curLoc
  modify fun s => { s with curLoc := loc }
  try compileAtomCore R what
  finally modify fun s => { s with curLoc := savedLoc }
where
  compileAtomCore (R : Expr) (what : String) : CompileM (Term × Array (Array Nat × Option Term)) := do
    match R.getAppFn.consumeMData with
    | .const .. => pure ()
    | .fvar f =>
      match ← kindOf f with
      | some (.eig _) => pure ()
      | some (.cvar n) => compileError m!"the {what} {R} has the clause variable {n} as its head symbol"
      | _ => compileError m!"the {what} {R} is not an atom"
    | _ => compileError m!"the {what} {R} is not an atom (its head is not a constant or an eigenvariable)"
    modify fun s => { s with posTypes := #[] }
    match decompose R (atom := true) with
    | .error msg => compileError m!"the {what} {R} is not supported: {msg}"
    | .ok (sym, pieces) =>
      let mut args := #[]
      for h : i in [0:pieces.size] do
        args := args.push (← match pieces[i] with
          | .level l => compileLevel l
          | .expr x => compileTerm x #[i])
      let a := Term.app sym args
      recordOcc a R #[]
      if (← get).opts.rewrite then
        if let some loc := (← get).curLoc then
          modify fun s => { s with atomLevels := s.atomLevels.insert loc s.levelMap }
      return (a, (← get).posTypes)

/-- 9b-2 (only with `byCases`): record the expression of an atom template, the first time it is seen. -/
def recordAtom (t : Term) (e : Expr) : CompileM Unit := do
  unless (← get).opts.byCases do return
  if (← get).atomRec.contains t then return
  let e ← instantiateMVars e
  let mut pairs : Array (FVarId × FVKind) := #[]
  let mut ok := true
  for f in (collectFVars {} e).fvarIds do
    match (← get).kinds[f]? with
    | some (.eig n) => pairs := pairs.push (f, .eig n)
    | some (.cvar n) => pairs := pairs.push (f, .cvar n)
    | _ => ok := false
  let lctx ← getLCtx
  let linst ← getLocalInstances
  -- the level variables in force: a universe parameter of `e` may be a level variable of the forest
  let lm := (← get).levelMap
  modify fun s => { s with atomRec := s.atomRec.insert t (e, lctx, linst, if ok then some pairs else none, lm) }

/-- Open the leading `∀` binders of `e` as local declarations and run `k` on them
(name, type, free variable) and the body. Only syntactic binders: no `whnf`. -/
partial def telescope {α} (e : Expr) (k : Array (Name × Expr × Expr) → Expr → CompileM α) : CompileM α :=
  go e #[]
where
  go (e : Expr) (acc : Array (Name × Expr × Expr)) : CompileM α := do
    match e.consumeMData with
    | .forallE n d b bi =>
      withLocalDecl n bi d fun x => go (b.instantiate1 x) (acc.push (n, d, x))
    | body => k acc body

def checkBinderType (n : Name) (d : Expr) : CompileM Unit := do
  let kinds := (← get).kinds
  if d.hasAnyFVar (fun f => kinds[f]? matches some .proof) then
    compileError m!"the type of binder {n} mentions a proof variable: {d}"
  if d.hasMVar then compileError m!"the type of binder {n} contains a metavariable: {d}"

/-- `A ∧ B` → `(A, B)`, likewise for `↔`. -/
def binApp? (c : Name) (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity c 2 then some (e.appFn!.appArg!, e.appArg!) else none

/-- The split paths of a clause formula (SPEC §4.2 and amendment 1): the opaque head `[]`,
and recursively the components of an `∧` head (`left`, `right`) and of an `↔` head (`mp`:
head `B` with premise `A`; `mpr`: head `A` with premise `B`). With `iffEq` (M9_PLAN 2.1), an
`↔` head `A ↔ B` also gives `[propEq]` (head `A = B`) and `[propEqSymm]` (head `B = A`),
after its other paths, so that with the option off the paths are exactly as before. -/
partial def splitPaths (e : Expr) : CompileM (List (List Split)) :=
  telescope e fun _ body => do
    if let some (a, b) := binApp? ``And body then
      return [[]] ++ (← splitPaths a).map (.left :: ·) ++ (← splitPaths b).map (.right :: ·)
    if let some (a, b) := binApp? ``Iff body then
      let eqs := if (← get).opts.iffEq then [[Split.propEq], [Split.propEqSymm]] else []
      return [[]] ++ (← splitPaths b).map (.mp :: ·) ++ (← splitPaths a).map (.mpr :: ·) ++ eqs
    return [[]]

/-- Does a split path end in an `iffEq` head? -/
def isIffEqPath (path : List Split) : Bool :=
  path.getLast? matches some .propEq | some .propEqSymm

/-- The equation `@Eq Prop a b` between two propositions. -/
def mkPropEq (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [Level.one]) (mkSort Level.zero) a b

/-- Run `k` for an `iffEq` path (M9_PLAN 2.1): if it cannot be compiled (for instance a side
whose template cannot be built), the path is dropped and reported in a note, as root split
paths are; the clause's other paths are unaffected. -/
def dropIffEqPath (shown : String) (k : CompileM Nat) : CompileM (Option Nat) := do
  let saved ← get
  try some <$> k
  catch ex =>
    let note := m!"solve_by_sat: the ↔-as-equation path {shown} is dropped:\n{ex.toMessageData}"
    set { saved with notes := saved.notes.push note }
    return none

/-- 9b: the elimination a head allows: `Or.elim` for `A ∨ B`, `Exists.elim` for `∃ x, A`. -/
def elimKindOf (body : Expr) : Option ElimKind :=
  let b := body.consumeMData
  if (binApp? ``Or b).isSome then some .or
  else if b.isAppOfArity ``Exists 2 then some .ex
  else none

/-- Classify binders: non-Prop binders become static variables of the given kind, Prop
binders are returned as hypotheses/premises. -/
def classifyBinders (bs : Array (Name × Expr × Expr)) (clauseVars : Bool) :
    CompileM (Array (String × Expr × Nat) × Array (Nat × Name × Expr) × Array BinderUse) := do
  let mut statics := #[]
  let mut props := #[]
  let mut uses := #[]
  for h : i in [0:bs.size] do
    let (n, d, x) := bs[i]
    checkBinderType n d
    if ← isProp d then
      setKind x .proof
      props := props.push (i, n, d)
      uses := uses.push BinderUse.hyp
    else
      let nm ← freshStatic n
      setKind x (if clauseVars then .cvar nm else .eig nm)
      let ty ← compileType d
      modify fun s => { s with varTypes := s.varTypes.push (nm, ty) }
      statics := statics.push (nm, d, i)
      uses := uses.push (.static nm)
  return (statics, props, uses)

/-- The result type of a type `∀ xs, R` (after the binders), in the current context. -/
partial def resultType {α} (d : Expr) (k : Expr → CompileM α) : CompileM α :=
  telescope d fun _ body => k body

/-- Is a variable of type `d` eligible for a data position (milestone 5, requirement 1):
its type is not a proposition, not a function type and not a Sort? -/
def dataEligible (d : Expr) : CompileM Bool := do
  let d := d.consumeMData
  if d.isForall || d.isSort then return false
  return !(← isProp d)

/-! ### 9c: candidate binders and eliminators (M9_PLAN 6.8, amendment 6.9) -/

/-- A candidate's type `T ps`: the inductive type, its parameters, and whether a constructor has a recursive field. -/
structure IndCand where
  T : Name
  type : Expr
  isRec : Bool

/-- The candidate test of 6.8 with 6.9's fix 1: `T ps` with `T` an inductive type in `Type u` (never `Prop`), no
index, not mutual, not nested, not reflexive; every constructor field is data (not a proof, not of function type),
and every recursive field has exactly the type `T ps`. The reason when it fails.

9c-2 (6.10): with `proofFields`, a propositional field is allowed. M9_PLAN 6.14, decision 3: a binder whose type is a
class (an instance binder) is never a candidate (6.11's decision 2 had only kept its proof fields out). -/
def inductCandidate (d : Expr) (proofFields : Bool := false) : MetaM (Except String IndCand) := do
  if let some C := ← isClass? (← instantiateMVars d) then
    return .error s!"it is an instance binder (its type is the class {C}): never an induction candidate (M9_PLAN 6.14)"
  let ty ← whnfR (← instantiateMVars d)
  let .const T us := ty.getAppFn | return .error "its type is not an inductive type"
  let some (.inductInfo v) := (← getEnv).find? T | return .error s!"its type {T} is not an inductive type"
  if v.numIndices != 0 then return .error s!"{T} is indexed"
  if v.all.length != 1 then return .error s!"{T} is mutual"
  if v.isNested then return .error s!"{T} is nested"
  if v.isReflexive then return .error s!"{T} is reflexive (a constructor takes a function returning it)"
  let ps := ty.getAppArgs
  unless ps.size == v.numParams do return .error s!"{T} is not applied to exactly its parameters"
  let sortL := match ← whnf (← inferType ty) with
    | .sort l => some l
    | _ => none
  let some l := sortL | return .error s!"the sort of {T} is not known"
  unless l.isNeverZero do return .error s!"{T} may be a proposition (its sort is not `Type u`)"
  let mut isRec := false
  for c in v.ctors do
    let cinfo ← getConstInfo c
    let cty ← instantiateForall (cinfo.type.instantiateLevelParams cinfo.levelParams us) ps
    let r ← forallTelescope cty fun fs _ => do
      let mut hasRec := false
      -- 9c-2 (`inductionProofFields`): the propositional fields seen so far
      let mut proofs : Array Expr := #[]
      for f in fs do
        let ft ← instantiateMVars (← inferType f)
        if ← isProp ft then
          unless proofFields do return Except.error s!"the field {(← f.fvarId!.getDecl).userName} of {c} is a proof"
          proofs := proofs.push f
          continue
        if proofFields && proofs.any (ft.containsFVar ·.fvarId!) then
          return Except.error s!"the type of the field {(← f.fvarId!.getDecl).userName} of {c} depends on a proof"
        if (← whnfR ft).isForall then
          return Except.error s!"the field {(← f.fvarId!.getDecl).userName} of {c} has a function type"
        if ft.getAppFn.constName? == some T then
          unless ft == ty do return Except.error s!"the recursive field {(← f.fvarId!.getDecl).userName} of {c} is not {ty}"
          hasRec := true
      return Except.ok hasRec
    match r with
    | .error e => return .error e
    | .ok b => isRec := isRec || b
  return .ok { T, type := ty, isRec }

/-- The shape of one minor premise: its number of binders, the positions of its fields among them, its induction
hypotheses as (binder position, field number), and its case term abstracted over the fields. -/
structure AltShape where
  nb : Nat
  fieldIdx : Array Nat
  ihs : Array (Nat × Nat)
  /-- The case term abstracted over the binders that are not induction hypotheses (`nonIH`, in order). -/
  tAbs : Expr
  /-- 9c-2: the positions of the case hypotheses (propositions without the motive). -/
  hypIdx : Array Nat := #[]
  /-- The positions of the fields and case hypotheses, in order (9c: the fields). -/
  nonIH : Array Nat := #[]
  deriving Inhabited

/-- The eliminator `elimName` applied to metavariables, its target assigned to `major` and its parameters unified:
the application, the motive's metavariable and the minor premises' metavariables, in order. Checks the shape: one
target, a motive with one binder, one minor premise per constructor of `T`. -/
def openElim (elimName : Name) (T : Name) (major : Expr) (listed : Bool := false) :
    MetaM (Expr × Expr × Array Expr) := do
  let info ← getElimInfo elimName
  unless info.targetsPos.size == 1 do throwError "{elimName} has {info.targetsPos.size} targets, not one"
  let e0 ← mkConstWithFreshMVarLevels elimName
  let (xs, _, _) ← forallMetaTelescope (← inferType e0)
  let mot := xs[info.motivePos]!
  let tgt := xs[info.targetsPos[0]!]!
  let nmb ← forallTelescopeReducing (← inferType mot) fun ys _ => pure ys.size
  unless nmb == 1 do throwError "the motive of {elimName} takes {nmb} arguments, not one"
  unless ← isDefEq (← inferType tgt) (← inferType major) do
    throwError "the target of {elimName} does not have the type of {major}"
  unless ← isDefEq tgt major do throwError "the target of {elimName} does not unify with {major}"
  let mut alts := #[]
  for h : k in [0:xs.size] do
    if k == info.motivePos || k == info.targetsPos[0]! then continue
    let ty ← instantiateMVars (← inferType xs[k])
    let concl ← forallTelescope ty fun _ c => pure c.getAppFn
    if concl == mot then alts := alts.push xs[k]
  if listed then
    -- 9c-2 (question 1 of the argument): every parameter is determined by the unification with the major premise
    for h : k in [0:xs.size] do
      if k == info.motivePos || k == info.targetsPos[0]! || alts.contains xs[k] then continue
      let v ← instantiateMVars xs[k]
      if v.hasMVar then
        let nm ← match (← inferType e0) with
          | ty => forallTelescope ty fun ys _ => do pure ((← ys[k]!.fvarId!.getDecl).userName)
        throwError "the parameter {nm} of {elimName} is not determined by the type of {major}"
  else
    let nctors := (← getConstInfoInduct T).ctors.length
    unless alts.size == nctors do throwError "{elimName} has {alts.size} minor premises, {T} has {nctors} constructors"
  return (mkAppN e0 xs, mot, alts)

/-- Does `e` contain the expression `x` (a metavariable or a free variable)? -/
def exprMentions (e x : Expr) : Bool := (e.find? (· == x)).isSome

/-- Read each minor premise of `openElim`'s result, before the motive is assigned: its fields (data, not functions),
its hypotheses (`motive f` with `f` one of its fields) and its case term (`motive t` in its conclusion). -/
def analyzeAlts (mot : Expr) (alts : Array Expr) (listed : Bool := false) (proofFields : Bool := false) :
    MetaM (Array AltShape) := do
  alts.mapM fun alt => do
    let ty ← instantiateMVars (← inferType alt)
    forallTelescope ty fun ys concl => do
      unless concl.getAppFn == mot && concl.getAppNumArgs == 1 do throwError "a minor premise does not conclude the motive"
      let mut fields : Array Expr := #[]
      let mut fieldIdx := #[]
      let mut ihs := #[]
      let mut hypIdx := #[]
      let mut nonIH : Array Expr := #[]
      let mut nonIHIdx := #[]
      for h : k in [0:ys.size] do
        let yt ← instantiateMVars (← inferType ys[k])
        if listed && exprMentions yt mot then
          -- 9c-2: `∀ zs, Q₁ → … → motive t` (the shape test has checked it)
          ihs := ihs.push (k, 0)
        else if !listed && yt.getAppFn == mot then
          unless yt.getAppNumArgs == 1 do throwError "an induction hypothesis is not `motive x`"
          let some f := fields.idxOf? yt.appArg! | throwError "an induction hypothesis is not on a field"
          ihs := ihs.push (k, f)
        else
          if ← isProp yt then
            -- 9c-2: a case hypothesis (a listed principle's premise without the motive, or a proof field)
            unless listed || proofFields do throwError "a field is a proof"
            hypIdx := hypIdx.push k
            nonIH := nonIH.push ys[k]
            nonIHIdx := nonIHIdx.push k
            continue
          if (← whnfR yt).isForall then throwError "a field has a function type"
          fields := fields.push ys[k]
          fieldIdx := fieldIdx.push k
          nonIH := nonIH.push ys[k]
          nonIHIdx := nonIHIdx.push k
      let tAbs ← mkLambdaFVars nonIH concl.appArg!
      if tAbs.hasLooseBVars then throwError "the case term depends on an induction hypothesis"
      return { nb := ys.size, fieldIdx, ihs, tAbs, hypIdx, nonIH := nonIHIdx }

/-- The eliminators for a candidate (6.9's fix 2): structural induction if the type is recursive, case analysis
otherwise; both when both have the shape and their case terms differ. Each as (name, with hypotheses). The default
is the registered eliminator, else `T.rec` / `T.casesOn`; `raw` always takes the latter. -/
def chooseElims (c : IndCand) (major : Expr) (raw : Bool) (proofFields : Bool := false) : MetaM (Array (Name × Bool)) := do
  let indE ← if raw then pure none else getCustomEliminator? #[major] true
  let casE ← if raw then pure none else getCustomEliminator? #[major] false
  let ind := indE.getD (c.T ++ `rec)
  let cas := casE.getD (c.T ++ `casesOn)
  let main := if c.isRec then (ind, true) else (cas, false)
  let other := if c.isRec then (cas, false) else (ind, true)
  -- the case terms of both, when both have the shape
  let terms (e : Name) : MetaM (Option (Array Expr)) := withNewMCtxDepth do
    try
      let (_, mot, alts) ← openElim e c.T major
      let sh ← analyzeAlts mot alts (proofFields := proofFields)
      return some (← sh.mapM fun a => instantiateMVars a.tAbs)
    catch _ => return none
  match ← terms main.1, ← terms other.1 with
  | some t1, some t2 =>
    if t1.size == t2.size && (t1.zip t2).all fun (a, b) => a.eqv b then return #[main]
    return #[main, other]
  | _, _ => return #[main]

/-! ### 9c-2: listed principles (M9_PLAN 6.10) -/

/-- 6.10's shape test (NOTES.md, "9c-2", step 3): `∀ (params) (motive : T params → Prop), minor premises →
∀ (x : T params), motive x`, in any order of arguments. Returns `T`, or the reason for the rejection. -/
def shapeTest (p : Name) : MetaM (Except String Name) := do
  let some ci := (← getEnv).find? p | return .error "unknown constant"
  forallTelescope ci.type fun xs concl => do
    let mot := concl.getAppFn
    unless mot.isFVar && xs.contains mot do return .error "its conclusion is not `motive x` with motive a binder"
    let motTy ← inferType mot
    let nb ← forallTelescope motTy fun ys _ => pure ys.size
    if nb != 1 then return .error s!"the motive takes {nb} arguments, not one"
    unless concl.getAppNumArgs == 1 do
      return .error s!"the conclusion applies the motive to {concl.getAppNumArgs} arguments"
    let major := concl.appArg!
    unless major.isFVar && xs.contains major do return .error "the conclusion's argument is not a binder"
    let .forallE _ D cod _ := motTy | return .error "the motive's type is not a function"
    match cod with
    | .sort .zero | .sort (.param _) => pure ()
    | _ => return .error s!"the motive's codomain {← ppExpr cod} is not Prop or Sort u"
    unless ← isDefEq (← inferType major) D do return .error "the major premise's type is not the motive's domain"
    let .const T _ := D.getAppFn | return .error s!"the motive's domain {← ppExpr D} is not a constant applied to arguments"
    if ← isProp D then return .error s!"the motive's domain {← ppExpr D} is a proposition"
    let mut minors := #[]
    let mut params := #[]
    for x in xs do
      if x == mot || x == major then continue
      let xt ← inferType x
      let isMinor ← forallTelescope xt fun _ c => pure (c.getAppFn == mot)
      if isMinor then minors := minors.push x
      else
        if xt.containsFVar mot.fvarId! then
          return .error s!"the argument {← x.fvarId!.getUserName} mentions the motive but does not conclude it"
        params := params.push x
    for x in params do
      unless D.containsFVar x.fvarId! do
        return .error s!"the argument {← x.fvarId!.getUserName} is not determined by the motive's domain {← ppExpr D}"
    if D.containsFVar mot.fvarId! then return .error "the motive's domain mentions the motive"
    for m in minors do
      let mn ← m.fvarId!.getUserName
      let mt ← inferType m
      if mt.containsFVar major.fvarId! then return .error s!"the minor {mn} mentions the major premise"
      for m' in minors do
        if m' != m && mt.containsFVar m'.fvarId! then return .error s!"the minor {mn} mentions another minor"
      let r ← forallTelescope mt fun bs c => do
        unless c.getAppNumArgs == 1 do
          return some s!"its conclusion applies the motive to {c.getAppNumArgs} arguments"
        if c.appArg!.containsFVar mot.fvarId! then return some "the motive is applied to a term that contains it"
        let mut proofs : Array Expr := #[]
        for b in bs do
          let bt ← inferType b
          if bt.containsFVar mot.fvarId! then
            let bad ← forallTelescope bt fun zs t => do
              unless t.getAppFn == mot && t.getAppNumArgs == 1 && !t.appArg!.containsFVar mot.fvarId! do
                return some "an induction hypothesis does not conclude `motive t`"
              for z in zs do
                if (← inferType z).containsFVar mot.fvarId! then
                  return some "the motive occurs in a premise of an induction hypothesis"
              return none
            if bad.isSome then return bad
          else if ← isProp bt then proofs := proofs.push b
          else
            if proofs.any (bt.containsFVar ·.fvarId!) then return some "a field's type depends on a proof"
            if (← whnfR bt).isForall || bt.isSort then
              return some s!"the field {← b.fvarId!.getUserName} has a function type or is a type"
        return none
      if let some e := r then return .error s!"minor {mn}: {e}"
    return .ok T

/-- 9c-2 (question 3 of the argument): the cases of a rule on binder `xb` as compared by the cover check: per minor
premise, its case term abstracted over the binders that are not induction hypotheses (so their types are compared
too), and its induction hypotheses, after the motive is assigned, abstracted the same way. -/
def caseSigs (elimName T : Name) (xb : Expr) (after : Array Expr) (body : Expr) (withIH listed proofFields : Bool) :
    MetaM (Array (Expr × Array Expr)) := withNewMCtxDepth do
  let stmtAfter ← mkForallFVars after body
  let motive ← mkLambdaFVars #[xb] stmtAfter
  let (_, mot, alts) ← openElim elimName T xb listed
  let shapes ← analyzeAlts mot alts listed proofFields
  unless ← isDefEq (← inferType mot) (← inferType motive) do throwError "the motive does not fit {elimName}"
  mot.mvarId!.assign motive
  let mut out := #[]
  for (alt, sh) in alts.zip shapes do
    let altTy ← instantiateMVars (← inferType alt)
    let r ← forallBoundedTelescope altTy (some sh.nb) fun ys _ => do
      let nonIH := sh.nonIH.map (ys[·]!)
      let tA ← instantiateMVars sh.tAbs
      let ihs ← if !withIH then pure #[] else
        sh.ihs.mapM fun (y, _) => do mkLambdaFVars nonIH (← instantiateMVars (← inferType ys[y]!))
      return (tA, ihs)
    out := out.push r
  return out

/-- 9c-2: does a rule with case signatures `e` cover one with `e'` (the same number of cases; case by case, the same
binders other than induction hypotheses, the same case term, and every induction hypothesis of `e'` among `e`'s)? -/
def coversCases (e e' : Array (Expr × Array Expr)) : Bool :=
  e.size == e'.size && (e.zip e').all fun ((t, hs), (t', hs')) => t == t' && hs'.all fun h => hs.any (· == h)

/-- 9c-2 mutation check `ihPrem`: the statement `stmt` of an induction hypothesis whose minor binder type is `raw`
(`∀ zs, Q₁ → … → motive t`), with the premises `Qᵢ` that no later binder mentions left out. -/
def dropIHPrems (raw stmt : Expr) : MetaM Expr := do
  let rec count (e : Expr) (n : Nat) : Nat := match e with
    | .forallE _ _ b _ => count b (n + 1)
    | _ => n
  let k := count raw 0
  forallBoundedTelescope stmt (some k) fun zs b => do
    let mut keep := #[]
    for h : q in [0:zs.size] do
      let z := zs[q]
      let used := b.containsFVar z.fvarId! ||
        (← (zs.extract (q + 1) zs.size).anyM fun z' => return (← inferType z').containsFVar z.fvarId!)
      if (← isProp (← inferType z)) && !used then continue
      keep := keep.push z
    mkForallFVars keep b

mutual
/-- Data positions (SPEC §6.9) for the variables `vars` (name, type) of a clause whose
premises have `Env = scope`: only in pass 2 of `compile`, only for eligible types, and
only when the type's head symbol is the head symbol of some data clause (a data position
that no data clause can match would only add clauses). -/
partial def dataPositions (vars : Array (String × Expr)) (scope : Array String) :
    CompileM (Array (String × Nat)) := do
  let some keys := (← get).dataKeys | return #[]
  let mut out := #[]
  for (b, d) in vars do
    unless ← dataEligible d do continue
    let saved ← get
    let compiled ← try some <$> compileAtom d s!"type of {b}" catch _ => pure none
    let some (tgt, tys) := compiled | set saved; continue
    unless (tgt.symKey.map keys.contains).getD false do set saved; continue
    let gid := (← get).goals.size
    modify fun s => { s with
      goals := s.goals.push { tgt, eig := #[], hyps := #[], env := Forest.sortStrs scope, tgtTypes := tys,
                              dataVar := some b },
      goalInfo := s.goalInfo.push {} }
    out := out.push (b, gid)
  return out

/-- Compile a data clause (SPEC §6.9): a constant of `H`, or an eigenvariable of function
type, whose result type is neither a proposition nor a Sort. Its non-Prop binders are
clause variables (with data positions of their own), its Prop binders are premises, its
head is the result type, and its value is `headExpr` applied to all its binders. -/
partial def compileDataClause (e : Expr) (env : Array String) (localOf : Option Nat)
    (origin : ClauseOrigin) (name : String) (levelParams : List Name) (headExpr : Expr) :
    CompileM Nat := do
  let cid := (← get).clauses.size
  modify fun s => { s with
    clauses := s.clauses.push { name, head := default, vars := #[], prems := #[], env := Forest.sortStrs env, localOf },
    clauseInfo := s.clauseInfo.push {} }
  let savedLevels := (← get).levelMap
  let mut lvars := #[]
  for p in levelParams do
    let v ← freshStatic p
    lvars := lvars.push v
    modify fun s => { s with levelMap := s.levelMap.insert p v, levelVars := s.levelVars.push v }
  let lvarsFinal := lvars
  try
    telescope e fun bs body => do
      let (vs, ps, uses) ← classifyBinders bs true
      let mut uses := uses
      let mut prems := #[]
      for (i, _, d) in ps do
        uses := uses.set! i (.prem prems.size)
        prems := prems.push d
      let (head, tys) ← compileAtom body s!"result type of {name}"
      -- the value template and the types of its positions
      modify fun s => { s with posTypes := #[] }
      let value ← compileTerm (mkAppN headExpr (bs.map (·.2.2))) #[]
      let rootTy ← compileType body
      let valueTypes := #[(#[], rootTy)] ++ ((← get).posTypes.filter (·.1 != #[]))
      let vars := lvarsFinal ++ vs.map (·.1)
      let scope := env ++ vars
      let mut premIds := #[]
      for d in prems do premIds := premIds.push (← compileGoal d scope)
      let dps ← dataPositions (vs.map fun (b, d, _) => (b, d)) scope
      modify fun s => { s with
        clauses := s.clauses.set! cid { name, head, vars, prems := premIds, env := Forest.sortStrs env,
                                         localOf, headTypes := tys, dataPos := dps, dataVal := some value,
                                         valueTypes },
        clauseInfo := s.clauseInfo.set! cid { origin, steps := #[.binders uses], levelVars := lvarsFinal, isData := true },
        dataHeads := match head.symKey with | some k => s.dataHeads.push k | none => s.dataHeads }
  finally modify fun s => { s with levelMap := savedLevels }
  return cid

/-- Compile a goal formula (SPEC §2.1) into a goal position with `Env = env`, its local
hypotheses, and the built-in clauses of a connective target. -/
partial def compileGoal (e : Expr) (env : Array String) (isRoot : Bool := false) : CompileM Nat := do
  let gid := (← get).goals.size
  modify fun s => { s with goals := s.goals.push { tgt := default, eig := #[], hyps := #[], env := Forest.sortStrs env },
                           goalInfo := s.goalInfo.push {} }
  telescope e fun bs body => do
    let (eigTys, hypBinders, uses) ← classifyBinders bs false
    let eigs := eigTys.map (·.1)
    if isRoot then modify fun s => { s with rootEigs := eigs }
    let scope := env ++ eigs
    let mut hyps := #[]
    -- an eigenvariable of function type with a data result is a data clause local to this
    -- goal position (milestone 5, requirement 2); a plain eigenvariable is not: it is
    -- already a grounding candidate (NOTES.md, milestone 5)
    for (_, d, i) in eigTys do
      if d.consumeMData.isForall then
        let isData ← resultType d fun r => do
          let r := r.consumeMData
          return !r.isSort && !(← isProp r)
        if isData then
          let (n, _, x) := bs[i]!
          discard <| compileDataClause d scope (some gid) (.localHyp gid i)
            s!"{n.eraseMacroScopes}" [] x
    for (i, n, d) in hypBinders do
      let hname := if n.hasMacroScopes then s!"{n.eraseMacroScopes}{i}@g{gid}" else s!"{n}"
      hyps := hyps ++ (← compileHyp d scope gid i hname isRoot)
    if isRoot then
      let lctx ← getLCtx
      let linst ← getLocalInstances
      modify fun s => { s with rootCtx := some (lctx, linst, bs.map (·.2.2)) }
    let (tgt, tys) ← compileAtom body "target" (some (.goal gid))
    recordAtom tgt body
    let ind := (← get).opts.induction
    modify fun s => { s with
      goals := s.goals.set! gid { tgt, eig := eigs, hyps, env := Forest.sortStrs env, tgtTypes := tys,
                                  eigPos := if ind then eigTys.map (·.2.2) else #[] },
      goalInfo := s.goalInfo.set! gid { binders := uses } }
    compileBuiltins gid body tgt tys scope
    -- 9c: the rules on its data binders (only with `induction`)
    if ind then compileInductions gid bs eigTys body env
    return gid

/-- One clause per split path of a local hypothesis. For a binder of the root goal, a path
that cannot be compiled gives no clause (amendment 2 of milestone 3) and a note. -/
partial def compileHyp (d : Expr) (scope : Array String) (gid i : Nat) (hname : String)
    (isRoot : Bool) : CompileM (Array Nat) := do
  let paths ← if isRoot then (try splitPaths d catch _ => pure [[]]) else splitPaths d
  let mut ids := #[]
  for path in paths do
    if isRoot then
      let saved ← get
      try
        ids := ids.push (← compileClauseAlong d scope (some gid) (.localHyp gid i) hname path)
      catch ex =>
        let shown := if path.isEmpty then hname else hname ++ "." ++ ".".intercalate (path.map Split.suffix)
        let note := m!"solve_by_sat: hypothesis {shown} is introduced but gives no clause:\n{ex.toMessageData}"
        set { saved with notes := saved.notes.push note }
    else if isIffEqPath path then
      let shown := hname ++ "." ++ ".".intercalate (path.map Split.suffix)
      if let some id ← dropIffEqPath shown (compileClauseAlong d scope (some gid) (.localHyp gid i) hname path) then
        ids := ids.push id
    else
      ids := ids.push (← compileClauseAlong d scope (some gid) (.localHyp gid i) hname path)
  return ids

/-- Compile the clause of a clause formula (SPEC §2.1) along one split path, with
`Env = env`. Every clause gets fresh binders, so split clauses share no static names. -/
partial def compileClauseAlong (e : Expr) (env : Array String) (localOf : Option Nat)
    (origin : ClauseOrigin) (base : String) (path : List Split) (levelParams : List Name := [])
    (caseOf : Option Nat := none) (elim : Bool := false) : CompileM Nat := do
  let name0 := if path.isEmpty then base else base ++ "." ++ ".".intercalate (path.map Split.suffix)
  let name := name0
  let cid := (← get).clauses.size
  modify fun s => { s with
    clauses := s.clauses.push { name, head := default, vars := #[], prems := #[], env := Forest.sortStrs env,
                                localOf, caseOf },
    clauseInfo := s.clauseInfo.push {},
    elimHint := none }
  -- universe parameters of a constant are level variables of this clause (SPEC §4.3)
  let savedLevels := (← get).levelMap
  let mut lvars := #[]
  for p in levelParams do
    let v ← freshStatic p
    lvars := lvars.push v
    modify fun s => { s with levelMap := s.levelMap.insert p v, levelVars := s.levelVars.push v }
  let rec go (T : Expr) (path : List Split) (vars : Array String) (prems : Array Expr)
      (steps : Array Step) (varTys : Array (String × Expr)) : CompileM Unit :=
    telescope T fun bs body => do
      let (vts, ps, uses) ← classifyBinders bs true
      let vs := vts.map (·.1)
      let varTys := varTys ++ vts.map fun (b, d, _) => (b, d)
      let mut uses := uses
      let mut prems := prems
      for (i, _, d) in ps do
        uses := uses.set! i (.prem prems.size)
        prems := prems.push d
      let vars := vars ++ vs
      let steps := steps.push (.binders uses)
      match path with
      | [] =>
        if elim then
          -- 9b (M9_PLAN 5.1): the elimination clause of the clause along this path: no head, the
          -- clause's premises and data positions, then its case positions
          let kind ← match elimKindOf body with
            | some k => pure k
            | none => compileError m!"internal: {body} is neither a disjunction nor an existential"
          let scope := env ++ vars
          let mut premIds := #[]
          for d in prems do premIds := premIds.push (← compileGoal d scope)
          let dps ← dataPositions varTys scope
          let ename := s!"{name}.{kind.name}"
          modify fun s => { s with
            clauses := s.clauses.set! cid { name := ename, head := .app s!"elim:{kind.name}" #[], vars, prems := premIds,
                                             env := Forest.sortStrs env, localOf, caseOf, dataPos := dps,
                                             elim := some kind },
            clauseInfo := s.clauseInfo.set! cid { origin, steps, levelVars := lvars } }
          let cs ← compileCases cid kind body (env ++ vars) ename
          modify fun s => { s with clauses := s.clauses.modify cid fun c => { c with cases := cs } }
        else
        -- the head first, so a bare-variable head (e.g. `Or.elim`) is reported as such
        let (head, tys) ← compileAtom body s!"head of {name}" (some (.clause cid))
        if origin matches .global _ | .localHyp .. | .caseHyp .. | .indHyp .. | .minorHyp .. then recordAtom head body
        let scope := env ++ vars
        let mut premIds := #[]
        for d in prems do premIds := premIds.push (← compileGoal d scope)
        let dps ← dataPositions varTys scope
        modify fun s => { s with
          clauses := s.clauses.set! cid { name, head, vars, prems := premIds, env := Forest.sortStrs env,
                                           localOf, caseOf, headTypes := tys, dataPos := dps },
          clauseInfo := s.clauseInfo.set! cid { origin, steps, levelVars := lvars },
          elimHint := elimKindOf body }
      | sp :: rest =>
        let some (a, b) := binApp? (if sp matches .left | .right then ``And else ``Iff) body
          | compileError m!"internal: split path {repr path} does not match the head {body}"
        -- the mutation check of M9_PLAN 2.2 swaps the two `iffEq` recipes (not the heads)
        let swap := (← get).opts.iffEqMutant
        match sp with
        | .left => go a rest vars prems (steps.push .andLeft) varTys
        | .right => go b rest vars prems (steps.push .andRight) varTys
        | .mp => go b rest vars (prems.push a) (steps.push (.iffMp prems.size)) varTys
        | .mpr => go a rest vars (prems.push b) (steps.push (.iffMpr prems.size)) varTys
        | .propEq => go (mkPropEq a b) rest vars prems (steps.push (if swap then .propEqSymm else .propEq)) varTys
        | .propEqSymm => go (mkPropEq b a) rest vars prems (steps.push (if swap then .propEq else .propEqSymm)) varTys
  try go e path lvars #[] #[] #[]
  finally modify fun s => { s with levelMap := savedLevels }
  -- 9b: a clause whose head is `A ∨ B` or `∃ x, A` also gives its elimination clause, right after it
  let hint := (← get).elimHint
  -- 9b-2: an excluded-middle clause gets its elimination clause whether or not `cases` is on
  if !elim && (((← get).opts.cases && (origin matches .global _ | .localHyp .. | .caseHyp .. | .indHyp .. | .minorHyp ..))
      || origin matches .em _) then
    if let some k := hint then
      let saved ← get
      try
        discard <| compileClauseAlong e env localOf origin base path levelParams caseOf (elim := true)
      catch ex =>
        let msg ← ex.toMessageData.toString
        set { saved with notes := saved.notes.push m!"solve_by_sat: cases: no {k.name} clause for {name0}: {msg}",
                         casesLeftOut := saved.casesLeftOut.push (s!"{name0}.{k.name}", msg) }
  return cid

/-- 9b (M9_PLAN 5.1, amendment 6.5): the case positions of elimination clause `cid`, whose head (in the
current context) is `body` and whose frame is `frame`. Each case position copies the frame: every
variable but a root eigenvariable gets a fresh name (fix 1), its free variable is compiled under that
name while the case hypotheses are, and its type template is the variable's under the copies. The case
hypothesis is compiled along each split path as a clause local to the case position; a path that does
not compile is left out, with a note. -/
partial def compileCases (cid : Nat) (kind : ElimKind) (body : Expr) (frame : Array String) (ename : String) :
    CompileM (Array Nat) := do
  let comps : Array Expr ← match kind with
    | .or => match binApp? ``Or body with
      | some (a, b) => pure #[a, b]
      | none => compileError m!"internal: {body} is not a disjunction"
    | .ex => pure #[body]
    | .falso => pure #[]
    | .induct => pure #[]
  let mut out := #[]
  for h : ci in [0:comps.size] do
    let s0 ← get
    let rootEigs := s0.rootEigs
    -- the copies (fix 1)
    let mut copies : Array (String × String) := #[]
    for v in frame do
      if rootEigs.contains v then copies := copies.push (v, v)
      else copies := copies.push ((← freshStatic ((v.splitOn "#").head!.toName)), v)
    let cmap : Std.HashMap String String :=
      copies.foldl (fun m (c, v) => if c == v then m else m.insert v c) {}
    let savedKinds := s0.kinds
    let savedLevels := s0.levelMap
    let j := s0.cases.size
    modify fun s => { s with cases := s.cases.push { elim := cid, idx := ci, frame := copies } }
    try
      -- compile under the copies: the frame's free variables and level parameters get the copies' names
      let fvs := savedKinds.toList.filterMap fun (f, k) => match k with
        | .eig n => (cmap[n]?).map (f, ·)
        | .cvar n => (cmap[n]?).map (f, ·)
        | _ => none
      modify fun s => { s with
        kinds := fvs.foldl (fun m (f, c) => match m[f]? with
          | some (.eig _) => m.insert f (.eig c)
          | some (.cvar _) => m.insert f (.cvar c)
          | _ => m) s.kinds,
        levelMap := s.levelMap.fold (fun m p v => m.insert p ((cmap[v]?).getD v)) {} }
      for (f, c) in fvs do
        let ty ← compileType (← instantiateMVars (← f.getType))
        modify fun s => { s with varTypes := s.varTypes.push (c, ty) }
      for (c, v) in copies do
        if c != v && savedLevels.toList.any (·.2 == v) then
          modify fun s => { s with levelVars := s.levelVars.push c }
      let caseName := s!"{ename}.case{ci + 1}"
      let compileHypAt (A : Expr) (scope : Array String) (idx : Nat) : CompileM Unit := do
        let paths ← try splitPaths A catch _ => pure [[]]
        for path in paths do
          let saved ← get
          try
            discard <| compileClauseAlong A scope none (.caseHyp j idx) caseName path [] (caseOf := some j)
          catch ex =>
            let shown := if path.isEmpty then caseName else caseName ++ "." ++ ".".intercalate (path.map Split.suffix)
            let msg ← ex.toMessageData.toString
            set { saved with notes := saved.notes.push m!"solve_by_sat: cases: the case hypothesis {shown} is left out:\n{msg}",
                             casesLeftOut := saved.casesLeftOut.push (shown, msg) }
      let scope := copies.map (·.1)
      match kind with
      | .ex =>
        let α := body.appFn!.appArg!
        let p := body.appArg!.consumeMData
        let n := if let .lam n .. := p then n else `x
        -- SPEC 2.1: an existential over a proposition is outside the class (amendment 6.5)
        if ← isProp α then
          compileError m!"{body} quantifies over a proposition (∃ h : P, …), which is outside the proof class"
        withLocalDecl n .default α fun x => do
          let xs ← freshStatic n
          setKind x (.eig xs)
          let ty ← compileType α
          modify fun s => { s with varTypes := s.varTypes.push (xs, ty),
                                   cases := s.cases.modify j fun cp => { cp with eig := #[xs] } }
          compileHypAt (p.beta #[x]).headBeta (scope.push xs) 1
      | _ => compileHypAt comps[ci] scope 0
    finally
      modify fun s => { s with kinds := savedKinds, levelMap := savedLevels }
    -- the case position's local clauses: its hypotheses' paths and their elimination clauses
    let cls := (← get).clauses
    let hs := (Array.range cls.size).filter fun c => cls[c]!.caseOf == some j
    modify fun s => { s with cases := s.cases.modify j fun cp => { cp with hyps := hs } }
    out := out.push j
  return out

/-- 9c (M9_PLAN 6.8, 6.9): the rules on the data binders of goal position `gid`, whose binders `bs` are open (with
`eigTys` their static ones) and whose target is `body`. For each candidate binder (`inductCandidate`), the rules of
`chooseElims`, each an induction clause with one re-entry position per minor premise: its fields are fresh
eigenvariables, its term is compiled from the minor's conclusion, and each induction hypothesis (`motive f`, the
statement after the binder with the binder at the field) is compiled along each split path as a clause local to the
position. The static motive check: the eliminator applied to the motive `fun b => ∀ (binders after b), body` and to
the binder must type-check, at the type `∀ (binders after b), body`. A binder that is not a candidate, or whose rule
fails, gets no rule; the reason is kept in `inductLeftOut` and a note.

9c-2 (M9_PLAN 6.10): after the default rules, one rule per listed principle of the candidate's type (`principles`),
unless a rule kept before it covers it (`coversCases`, question 3 of the argument). A minor premise's propositions
without the motive (a listed principle's premises, or proof fields with `inductionProofFields`) are case hypotheses,
compiled like the induction hypotheses as clauses local to the position (origin `.minorHyp`). -/
partial def compileInductions (gid : Nat) (bs : Array (Name × Expr × Expr)) (eigTys : Array (String × Expr × Nat))
    (body : Expr) (env : Array String) : CompileM Unit := do
  let pf := (← get).opts.proofFields
  let mutant := (← get).opts.inductionUsingMutant
  for (nm, d, i) in eigTys do
    let shown := s!"{bs[i]!.1.eraseMacroScopes}"
    let xb := bs[i]!.2.2
    let r ← inductCandidate d pf
    let some cand := (match r with | .ok c => some c | .error _ => none) | do
      let why := match r with | .error w => w | .ok _ => ""
      -- a binder whose type is not an inductive type at all (a function, a type, a predicate) is not reported
      unless why.endsWith "is not an inductive type" do
        modify fun s => { s with inductLeftOut := s.inductLeftOut.push (shown, why),
                                 notes := s.notes.push m!"solve_by_sat: induction: no rule on {shown}: {why}" }
    let elims ← chooseElims cand xb (← get).opts.inductionRaw pf
    let listedHere := ((← get).principles.filter (·.2 == cand.T)).map (·.1)
    let after := (bs.extract (i + 1) bs.size).map (·.2.2)
    let renv := env ++ (eigTys.filter (·.2.2 < i)).map (·.1)
    -- 9c-2: the major premise the `params` mutation unifies a listed principle with
    let firstSameT ← do
      let mut out := xb
      for (_, d', i') in eigTys do
        if (← whnfR (← instantiateMVars d')).getAppFn.constName? == some cand.T then
          out := bs[i']!.2.2; break
      pure out
    -- the case signatures of the rules kept so far (only when a principle is listed for this type)
    let mut kept : Array (String × Array (Expr × Array Expr)) := #[]
    let todo := elims.map (fun (n, w) => (n, w, false)) ++ listedHere.map (fun n => (n, true, true))
    for (elimName, withIH, isListed) in todo do
      let ename := s!"{elimName}.{shown}"
      let mut sig? : Option (Array (Expr × Array Expr)) := none
      if !listedHere.isEmpty then
        sig? ← try some <$> caseSigs elimName cand.T xb after body withIH isListed pf catch _ => pure none
        if isListed then
          if let some sig := sig? then
            if let some (byName, _) := kept.find? (coversCases ·.2 sig) then
              modify fun s => { s with inductCovered := s.inductCovered.push (ename, byName),
                                       notes := s.notes.push m!"solve_by_sat: induction: {ename} is left out: covered by {byName}" }
              continue
      let saved ← get
      try
        let stmtAfter ← mkForallFVars after body
        let motive ← mkLambdaFVars #[xb] stmtAfter
        let paramMut := isListed && mutant == "params"
        let (app, mot, alts) ← openElim elimName cand.T (if paramMut then firstSameT else xb) (listed := isListed)
        let shapes ← analyzeAlts mot alts (listed := isListed) (proofFields := pf)
        unless ← isDefEq (← inferType mot) (← inferType motive) do throwError "the motive does not fit {elimName}"
        mot.mvarId!.assign motive
        let app ← instantiateMVars app
        if isListed && app.getAppFn.hasLevelMVar then
          throwError "a universe of {elimName} is not determined by the type of {shown}"
        -- the static motive check (M9_DESIGN 5.3)
        unless paramMut do
          unless ← isTypeCorrect app do throwError "the motive check failed: {app} is not type-correct"
          unless ← isDefEq (← inferType app) stmtAfter do throwError "the motive check failed: wrong type"
        let cid := (← get).clauses.size
        modify fun s => { s with
          clauses := s.clauses.push { name := ename, head := .app "elim:induct" #[], vars := #[], prems := #[], env := #[],
                                      localOf := none, elim := some .induct, induct := some (gid, nm) },
          clauseInfo := s.clauseInfo.push { origin := .induct gid i elimName } }
        let mut js := #[]
        for h : k in [0:alts.size] do
          let sh := shapes[k]!
          let altTy ← instantiateMVars (← inferType alts[k])
          let j ← forallBoundedTelescope altTy (some sh.nb) fun ys _ => do
            let fields := sh.fieldIdx.map (ys[·]!)
            let mut names := #[]
            for f in fields do
              let fn ← freshStatic (← f.fvarId!.getDecl).userName
              setKind f (.eig fn)
              let ty ← compileType (← instantiateMVars (← inferType f))
              modify fun s => { s with varTypes := s.varTypes.push (fn, ty) }
              names := names.push fn
            for (y, _) in sh.ihs do setKind ys[y]! .proof
            for y in sh.hypIdx do setKind ys[y]! .proof
            let t := (sh.tAbs.beta (sh.nonIH.map (ys[·]!))).headBeta
            let savedLoc := (← get).curLoc
            modify fun s => { s with posTypes := #[], curLoc := none }
            let tT ← try compileTerm t #[] finally modify fun s => { s with curLoc := savedLoc }
            let tys := (← get).posTypes
            let ihMutant := (← get).opts.ihMutant
            let renvJ := if ihMutant then renv.push nm else renv
            let j := (← get).cases.size
            let re : ReEntry := { goal := gid, binder := nm, term := tT, renv := renvJ, termTypes := tys }
            let cp : CasePos := { elim := cid, idx := k, eig := names, reentry := some re }
            modify fun s => { s with cases := s.cases.push cp }
            if withIH then
              for (y, _) in sh.ihs do
                -- the hypothesis `motive f`; the mutation check states it at the binder itself
                let stmt ← if ihMutant then pure stmtAfter
                  else pure (Expr.headBeta (← instantiateMVars (← inferType ys[y]!)))
                -- 9c-2 mutation check `ihPrem`: the premises `Qᵢ` of a listed principle's hypothesis dropped
                let stmt ← if isListed && mutant == "ihPrem" then dropIHPrems (← inferType ys[y]!) stmt else pure stmt
                -- 6.11: a listed principle's hypothesis comes from the principle's type, so it is preprocessed (SPEC 4.1)
                -- like every other clause; 9c's are built from the preprocessed `stmtAfter` and stay as they are
                let stmt ← if isListed && mutant != "noPreprocess" then preprocess stmt else pure stmt
                let iname := s!"ih.{shown}.{k + 1}.{y}"
                compileLocalToCase stmt (renvJ ++ names) (.indHyp j y) iname j "the hypothesis"
            -- 9c-2: the case hypotheses (the mutation check `dropField` leaves out those from proof fields)
            unless !isListed && mutant == "dropField" do
              for y in sh.hypIdx do
                let stmt ← instantiateMVars (← inferType ys[y]!)
                -- 6.11: from the constructor's or the principle's type, so preprocessed (SPEC 4.1) like every clause
                let stmt ← if mutant == "noPreprocess" then pure stmt else preprocess stmt
                let hname := s!"hyp.{shown}.{k + 1}.{y}"
                -- the mutation check `wrongField`: the fields rotated by one while the hypothesis is compiled
                let rotate := mutant == "wrongField" && fields.size > 1
                if rotate then
                  for h : q in [0:fields.size] do setKind fields[q] (.eig names[(q + 1) % fields.size]!)
                try compileLocalToCase stmt (renvJ ++ names) (.minorHyp j y) hname j "the case hypothesis"
                finally
                  if rotate then
                    for h : q in [0:fields.size] do setKind fields[q] (.eig names[q]!)
            let cls := (← get).clauses
            let hs := (Array.range cls.size).filter fun c => cls[c]!.caseOf == some j
            modify fun s => { s with cases := s.cases.modify j fun cp => { cp with hyps := hs } }
            return j
          js := js.push j
        modify fun s => { s with clauses := s.clauses.modify cid fun c => { c with cases := js } }
        if let some sig := sig? then kept := kept.push (ename, sig)
      catch ex =>
        let msg ← ex.toMessageData.toString
        set { saved with notes := saved.notes.push m!"solve_by_sat: induction: no rule {elimName} on {shown}: {msg}",
                         inductLeftOut := saved.inductLeftOut.push (s!"{elimName}.{shown}", msg) }

/-- 9c: a hypothesis of a re-entry position, compiled along each split path as a clause local to case position `j`;
a path that cannot be compiled is left out with a note (9c's induction hypotheses, 9c-2's case hypotheses). -/
partial def compileLocalToCase (stmt : Expr) (env : Array String) (origin : ClauseOrigin) (name : String) (j : Nat)
    (what : String) : CompileM Unit := do
  for path in ← (try splitPaths stmt catch _ => pure [[]]) do
    let saved' ← get
    try
      discard <| compileClauseAlong stmt env none origin name path [] (caseOf := some j)
    catch ex =>
      let msg ← ex.toMessageData.toString
      set { saved' with notes := saved'.notes.push m!"solve_by_sat: induction: {what} {name} is left out:\n{msg}",
                        inductLeftOut := saved'.inductLeftOut.push (name, msg) }

/-- Built-in clauses of a connective target (SPEC §4.2 table). Their head is the target. -/
partial def compileBuiltins (gid : Nat) (R : Expr) (tgt : Term) (tys : Array (Array Nat × Option Term))
    (scope : Array String) : CompileM Unit := do
  let mk (name : String) (k : Builtin) (vars : Array String) (prems : Array Expr)
      (varTys : Array (String × Expr) := #[]) : CompileM Unit := do
    let cid := (← get).clauses.size
    modify fun s => { s with
      clauses := s.clauses.push { name, head := tgt, vars, prems := #[], env := Forest.sortStrs scope,
                                  localOf := some gid, headTypes := tys, builtin := true },
      clauseInfo := s.clauseInfo.push {} }
    let mut premIds := #[]
    for d in prems do premIds := premIds.push (← compileGoal d (scope ++ vars))
    let uses := vars.map BinderUse.static ++ (Array.range prems.size).map BinderUse.prem
    let dps ← dataPositions varTys (scope ++ vars)
    modify fun s => { s with
      clauses := s.clauses.modify cid fun c => { c with prems := premIds, dataPos := dps },
      clauseInfo := s.clauseInfo.set! cid { origin := .builtin k, steps := #[.binders uses] } }
  let R := R.consumeMData
  if let some (a, b) := binApp? ``And R then
    mk "And.intro" .andIntro #[] #[a, b]
  else if let some (a, b) := binApp? ``Or R then
    mk "Or.inl" .orInl #[] #[a]
    mk "Or.inr" .orInr #[] #[b]
  else if let some (a, b) := binApp? ``Iff R then
    mk "Iff.intro" .iffIntro #[] #[← mkArrow a b, ← mkArrow b a]
  else if R.isConstOf ``True then
    mk "True.intro" .trueIntro #[] #[]
  else if R.isAppOfArity ``Exists 2 then
    let α := R.appFn!.appArg!
    let p := R.appArg!.consumeMData
    if ← isProp α then
      compileError m!"the target {R} quantifies over a proposition (∃ h : P, …), which is outside the proof class"
    let n := if let .lam n .. := p then n else `w
    withLocalDecl n .default α fun w => do
      let nm ← freshStatic n
      setKind w (.cvar nm)
      let ty ← compileType α
      modify fun s => { s with varTypes := s.varTypes.push (nm, ty) }
      -- `∃ x, A` with a literal `fun`; otherwise η-expanded: `A := p w`
      let body := if let .lam _ _ b _ := p then b.instantiate1 w else mkApp p w
      mk "Exists.intro" .existsIntro #[nm] #[body] #[(nm, α)]
end

/-! ## 9a-2: equality rules made per use (M9_PLAN 3.1, amendment 6.1)

`addRules` runs after the forest is compiled. `Rules.select` (pure, `SolveBySat/Forest.lean`) picks
the occurrences; for each, the statement and proof are built here from the recorded expression, in
its local context, and checked (the static motive check); the statement is compiled as a clause (a
global clause, or one local to the root), and that clause must equal `Rules.mkRule`'s up to the
names of its variables, or the compiler stops with an internal error. Then the equality core is
selected on the forest with the rules (`Rules.selectCore`) and built the same way. No declaration
is added: the decoder applies the stored proof. -/

/-- The free variables of `es` and, recursively, of their types, in local-context order. -/
def ctxClosure (es : Array Expr) : MetaM (Array Expr) := do
  let mut seen : Std.HashSet FVarId := {}
  let mut todo : Array FVarId := es.foldl (fun acc e => acc ++ (collectFVars {} e).fvarIds) #[]
  while !todo.isEmpty do
    let f := todo.back!
    todo := todo.pop
    if seen.contains f then continue
    seen := seen.insert f
    let ty ← instantiateMVars (← f.getType)
    todo := todo ++ (collectFVars {} ty).fvarIds
  let lctx ← getLCtx
  return (lctx.sortFVarsByContextOrder seen.toArray).map mkFVar

/-- Open local declarations `x_i : tys[i]` (default binders) and run `k` on them. -/
partial def withLocals {α} (base : String) (tys : Array Expr) (k : Array Expr → CompileM α) : CompileM α :=
  go 0 #[]
where
  go (i : Nat) (acc : Array Expr) : CompileM α := do
    if h : i < tys.size then
      withLocalDeclD (.mkSimple s!"{base}{i}") tys[i] fun x => go (i + 1) (acc.push x)
    else k acc

/-- The type of argument `j` of `f` applied to `args`, as `f`'s binder type there (preprocessed). -/
def argBinderType (f : Expr) (args : Array Expr) (j : Nat) : MetaM Expr := do
  let t ← instantiateForall (← inferType f) (args.extract 0 j)
  match ← whnf t with
  | .forallE _ d _ _ => preprocess d
  | _ => throwError "argument {j} of {f} has no binder"

/-- What a substitution or congruence rule is, before it is compiled: its statement, its proof,
the context's free variables it is abstracted over (`hvars`), and the types for `Rules.mkRule`. -/
structure BuiltRule where
  stmt : Expr
  proof : Expr
  types : Rules.RuleTypes := { posLvl := default, posTy := default }

/-- Build (in the occurrence's local context) the statement and proof of a substitution or
congruence rule, and run the static motive check: the motive `fun y => f(…y…)`, with the other term
positions as placeholders, and the proof are type-checked, and the proof's type must be the
statement. Throws (the rule is dropped) on any failure. -/
def buildSubstCongr (key : Rules.Key) (occ : Rules.Occ) : CompileM BuiltRule := do
  let s ← get
  let some (e, lctx, linst) := s.nodes[(occ.loc, occ.path)]? | throwError "internal: no recorded occurrence"
  let atomT := Rules.atomAt { goals := s.goals, clauses := s.clauses } occ.loc
  let some node := Rules.subtermAt atomT occ.path | throwError "internal: no node at the occurrence"
  let some sig := (Rules.sigKey node) >>= (s.sigs[·]?) | throwError "internal: no signature"
  withLCtx lctx linst do
    let e := e.consumeMData
    let f := e.getAppFn.consumeMData
    let args := e.getAppArgs
    let off := sig.offset
    let k := key.pos - off
    let J := (Array.range args.size).filter fun j => j != k && sig.mask[off + j]!
    let τ ← argBinderType f args k
    let u := (← getLevel τ).normalize
    let tJ ← J.mapM fun j => (argBinderType f args j : MetaM Expr)
    let ρ ← preprocess (← inferType e)
    let uρ := (← getLevel ρ).normalize
    -- the context: the head (an `app` node), the arguments at the other positions, and the types
    let ctxArgs := (Array.range args.size).filter (fun j => j != k && !sig.mask[off + j]!) |>.map (args[·]!)
    let ctx ← ctxClosure (#[f, τ, ρ] ++ ctxArgs ++ tJ)
    for x in ctx do
      if ← isProp (← inferType x) then throwError "the context mentions the hypothesis {x}"
    let some (_, _, rootFVs) := s.rootCtx | throwError "internal: no root context"
    match key.row with
    | .ground => unless ctx.isEmpty do throwError "internal: a ground context with free variables {ctx}"
    | .root => unless ctx.all rootFVs.contains do throwError "internal: a root context with other variables {ctx}"
    | .hvars => pure ()
    let abs := if key.row == .hvars then ctx else #[]
    withLocalDeclD `a τ fun a => withLocalDeclD `b τ fun b => withLocals "x" tJ fun xs => do
      let nodeWith (y : Expr) : Expr := Id.run do
        let mut as := args.set! k y
        for h : i in [0:J.size] do as := as.set! J[i] xs[i]!
        return mkAppN f as
      let hTy := mkApp3 (mkConst ``Eq [u]) τ a b
      -- the static motive check
      let motive ← withLocalDeclD `y τ fun y => mkLambdaFVars #[y] (nodeWith y)
      Meta.check motive
      withLocalDeclD `h hTy fun h => do
        let (stmt, proof) ← if key.kind == .congr then do
            let body := mkApp3 (mkConst ``Eq [uρ]) ρ (nodeWith a) (nodeWith b)
            let pf := mkApp6 (mkConst ``congrArg [u, uρ]) τ ρ a b motive h
            pure (← mkForallFVars (abs ++ #[a, b] ++ xs ++ #[h]) body, ← mkLambdaFVars (abs ++ #[a, b] ++ xs ++ #[h]) pf)
          else
            withLocalDeclD `hp (nodeWith b) fun hp => do
              let cg := mkApp6 (mkConst ``congrArg [u, Level.one]) τ (mkSort Level.zero) a b motive h
              let pf := mkApp4 (mkConst ``Eq.mpr [Level.zero]) (nodeWith a) (nodeWith b) cg hp
              pure (← mkForallFVars (abs ++ #[a, b] ++ xs ++ #[h, hp]) (nodeWith a),
                    ← mkLambdaFVars (abs ++ #[a, b] ++ xs ++ #[h, hp]) pf)
        let stmt ← preprocess stmt
        Meta.check proof
        unless ← isDefEq (← inferType proof) stmt do
          throwError "the proof's type {← inferType proof} is not the statement {stmt}"
        -- the types for `Rules.mkRule`, compiled in the occurrence's context, with its universe
        -- parameters' level variables (state restored)
        let saved ← get
        let types ← try
            modify fun st => { st with levelMap := (saved.atomLevels.get? occ.loc).getD {} }
            pure { posLvl := ← compileLevel u, posTy := ← compileTerm τ #[],
                   resLvl := ← compileLevel uρ, resTy := ← compileTerm ρ #[] : Rules.RuleTypes }
          finally set saved
        return { stmt, proof, types }

/-- Build a core rule (`refl`, `symm`, `trans`) at the type of the `Eq` atom at `occ.loc`. -/
def buildCore (key : Rules.Key) (occ : Rules.Occ) : CompileM BuiltRule := do
  let s ← get
  let some ((e : Expr), lctx, linst) := s.nodes[(occ.loc, (#[] : Array Nat))]? | throwError "internal: no recorded Eq atom"
  withLCtx lctx linst do
    let e := e.consumeMData
    let Expr.const _ [u] := e.getAppFn | throwError "internal: not an Eq atom: {e}"
    let τ := e.getAppArgs[0]!
    let ctx ← ctxClosure #[τ]
    for x in ctx do
      if ← isProp (← inferType x) then throwError "the type mentions the hypothesis {x}"
    let abs := if key.row == .hvars then ctx else #[]
    let eq := fun (a b : Expr) => mkApp3 (mkConst ``Eq [u]) τ a b
    withLocalDeclD `x τ fun x => withLocalDeclD `y τ fun y => withLocalDeclD `z τ fun z => do
      let (stmt, proof) ← match key.kind with
        | .refl => pure (← mkForallFVars (abs ++ #[x]) (eq x x),
                         ← mkLambdaFVars (abs ++ #[x]) (mkApp2 (mkConst ``Eq.refl [u]) τ x))
        | .symm => withLocalDeclD `h (eq x y) fun h => do
            pure (← mkForallFVars (abs ++ #[x, y, h]) (eq y x),
                  ← mkLambdaFVars (abs ++ #[x, y, h]) (mkApp4 (mkConst ``Eq.symm [u]) τ x y h))
        | _ => withLocalDeclD `h₁ (eq x y) fun h₁ => withLocalDeclD `h₂ (eq y z) fun h₂ => do
            pure (← mkForallFVars (abs ++ #[x, y, z, h₁, h₂]) (eq x z),
                  ← mkLambdaFVars (abs ++ #[x, y, z, h₁, h₂]) (mkApp6 (mkConst ``Eq.trans [u]) τ x y z h₁ h₂))
      let stmt ← preprocess stmt
      Meta.check proof
      unless ← isDefEq (← inferType proof) stmt do
        throwError "the proof's type {← inferType proof} is not the statement {stmt}"
      return { stmt, proof }

/-- Compile a built rule's statement as a clause (global, or local to the root), check its shape
against the pure construction `pureC`, and record it. On a compile failure the rule is dropped with
a note (state restored); a shape mismatch is an internal error. -/
def installRule (key : Rules.Key) (name : String) (b : BuiltRule) (pureC : ClauseT × Option Nat)
    (pos8a : Nat) : CompileM Unit := do
  let s ← get
  let some (rlctx, rlinst, rootFVs) := s.rootCtx | throwError "internal: no root context"
  let k := s.rules.size
  let lps := if key.row == .hvars then (collectLevelParams {} b.stmt).params.toList else []
  let root := key.row == .root
  let saved ← get
  let cid? ← try
      some <$> (if root then
        withLCtx rlctx rlinst (compileClauseAlong b.stmt (s.goals[0]!.env ++ s.goals[0]!.eig) (some 0) (.rule k) name [] lps)
      else compileClauseAlong b.stmt #[] none (.rule k) name [] lps)
    catch ex =>
      let msg ← ex.toMessageData.toString
      set { saved with notes := saved.notes.push m!"solve_by_sat: rewrite: the rule {name} is dropped: {msg}",
                       ruleStats := { saved.ruleStats with dropped := saved.ruleStats.dropped.push (name, msg) } }
      pure none
  let some cid := cid? | return
  let st ← get
  let cl := st.clauses[cid]!
  let .mk _ ph _ pps := pureC.1
  let mine := #[cl.head] ++ cl.prems.map (st.goals[·]!.tgt)
  let theirs := #[ph] ++ (pps.map fun | .mk t _ _ => t).toArray
  unless Rules.alphaEq mine theirs && cl.localOf == pureC.2 do
    throwError "solve_by_sat: internal: the compiled rule {name} is {mine.toList} (local to {cl.localOf}), \
      not the clause {theirs.toList} (local to {pureC.2}) of the selection (M9_PLAN 3.1)"
  let (stmt, proof) ← if root then
      withLCtx rlctx rlinst do pure (← mkForallFVars rootFVs b.stmt, ← mkLambdaFVars rootFVs b.proof)
    else pure (b.stmt, b.proof)
  modify fun s => { s with rules := s.rules.push { key, name, clause := cid, stmt, proof, levelParams := lps,
                                                    rootLocal := root, pos8a } }

/-- 9a-5 (M9_PLAN 6.7, M9_DESIGN 6.5): the types of the middle variant's candidate endpoints, for `typed`. A
node's type is that of its parent's argument (the parent is a recorded rigid node): `inferType` in the
parent's local context, preprocessed, compiled under the atom's level variables, the state restored. A node
whose type cannot be had is left out of the map (its type is unknown, and unifies). -/
def middleNodeTypes (F : Forest) : CompileM (Std.HashMap (Rules.Loc × Array Nat) Term) := do
  let s ← get
  let mut out : Std.HashMap (Rules.Loc × Array Nat) Term := {}
  for (loc, q) in Rules.middleCandidates F s.sigs s.opts.rewriteIneligibleMutant do
    let p := q.pop
    let some (e, lctx, linst) := s.nodes[(loc, p)]? | continue
    let some parent := Rules.subtermAt (Rules.atomAt F loc) p | continue
    let some sig := (Rules.sigKey parent) >>= (s.sigs[·]?) | continue
    if q.back! < sig.offset then continue
    let some arg := e.consumeMData.getAppArgs[q.back! - sig.offset]? | continue
    let saved ← get
    let ty? ← try
        withLCtx lctx linst do
          let τ ← preprocess (← instantiateMVars (← inferType arg))
          modify fun st => { st with levelMap := (saved.atomLevels.get? loc).getD {} }
          some <$> compileTerm τ #[]
      catch _ => pure none
      finally set saved
    if let some ty := ty? then out := out.insert (loc, q) ty
  return out

/-- Add the equality rules (M9_PLAN 3.1) to the compiled forest. `H` decides which core kinds are
left out (a polymorphic `Eq.refl`, `Eq.symm` or `Eq.trans` that H already has). -/
def addRules (H : Array Name) : CompileM Unit := do
  let s ← get
  let opts := s.opts
  let F0 : Forest := { goals := s.goals, clauses := s.clauses }
  let syms := opts.rewriteSymbols.map (·.map fun n => s!"c:{n}")
  -- 9a-5: the middle variant (the liberal one when both are on)
  let middle : Option Rules.Middle := if opts.rewriteMiddle && !opts.rewriteLiberal then
      some (opts.rewriteMiddleVersion.getD Rules.Middle.chosen) else none
  let nodeTypes ← if middle == some .typed then middleNodeTypes F0 else pure {}
  let sel := Rules.select F0 s.sigs syms (liberal := opts.rewriteLiberal) (mutant := opts.rewriteIneligibleMutant)
    (fixMutant := opts.rewriteLiberalFixMutant) (middle := middle) (nodeTypes := nodeTypes)
    (middleMutant := opts.rewriteMiddleMutant)
  let st0 : RuleStats := { sources := sel.sources.size, symbols := sel.symbols, liberalExtra := sel.liberalExtra,
                           broken := sel.broken, noRow := sel.noRow, sigs := s.sigs,
                           liberal := sel.liberal.map (·.1), selected := sel.rules.map (·.1), middle }
  modify fun s => { s with ruleStats := st0 }
  let mut idx := 0
  let mut congrIds : Array Nat := #[]
  for (key, occ) in sel.rules do
    let name := Rules.ruleName s.sigs key idx
    idx := idx + 1
    let saved ← get
    let built ← try some <$> buildSubstCongr key occ
      catch ex =>
        let msg ← ex.toMessageData.toString
        set { saved with notes := saved.notes.push m!"solve_by_sat: rewrite: the rule {name} is dropped by the static motive check: {msg}",
                         ruleStats := { saved.ruleStats with dropped := saved.ruleStats.dropped.push (name, msg) } }
        pure none
    let some b := built | continue
    -- the context mutation (testing only): the proof of a rule of the same kind, symbol and position
    -- in another context
    let b ← if !opts.rewriteContextMutant then pure b else do
      let other := sel.liberal.find? fun (k', _) => k'.kind == key.kind && k'.symbol == key.symbol &&
        k'.pos == key.pos && k' != key
      match other with
      | none => pure b
      | some (k', o') =>
        let saved ← get
        let b' ← try some <$> buildSubstCongr k' o' catch _ => set saved; pure none
        pure (match b' with | some b' => { b with proof := b'.proof } | none => b)
    let pureC := Rules.mkRule F0 s.sigs key occ b.types name s!"{name}."
    let before := (← get).clauses.size
    installRule key name b pureC (key.pos8a s.sigs)
    if key.kind == .congr && (← get).clauses.size > before then congrIds := congrIds.push before
  -- the equality core, on the forest with the rules
  let s ← get
  let F1 : Forest := { goals := s.goals, clauses := s.clauses }
  let skip := #[(``Eq.refl, Rules.Kind.refl), (``Eq.symm, .symm), (``Eq.trans, .trans)].filterMap fun (n, k) =>
    if H.contains n then some k else none
  for (key, occ) in Rules.selectCore F1 sel.sources congrIds skip opts.eqTrans do
    let name := Rules.ruleName s.sigs key idx
    idx := idx + 1
    let saved ← get
    let built ← try some <$> buildCore key occ
      catch ex =>
        let msg ← ex.toMessageData.toString
        set { saved with notes := saved.notes.push m!"solve_by_sat: rewrite: the rule {name} is dropped by the static check: {msg}",
                         ruleStats := { saved.ruleStats with dropped := saved.ruleStats.dropped.push (name, msg) } }
        pure none
    let some b := built | continue
    installRule key name b (Rules.mkCore key name s!"{name}.") 0

/-- 9a-4 (M9_PLAN 6.3): leave out the generated rules that another kept clause duplicates or covers
(`Rules.trim`, on the compiled forest), and renumber the clauses, goal positions and rules. -/
def applyTrim : CompileM Unit := do
  let s ← get
  let F : Forest := { goals := s.goals, clauses := s.clauses, varTypes := s.varTypes,
                      groundTypes := s.groundOrder.map (fun t => (t, s.groundTypes[t]!)), levelVars := s.levelVars,
                      cases := s.cases }
  let isRule := fun (c : Nat) => (s.clauseInfo[c]!.origin matches ClauseOrigin.rule _ : Bool)
  let res := Rules.trim F isRule
  let ruleOf := fun (c : Nat) => (match s.clauseInfo[c]!.origin with | .rule k => s.rules[k]? | _ => none : Option RuleInfo)
  let nameOf := fun (c : Nat) => F.clauses[c]!.name
  let trimmed := res.removed.map fun r =>
    let R := (ruleOf r.clause).get!
    (R.name, R.key, r.reason, nameOf r.coverer)
  let skipped := res.skipped.map fun (r, b, e) => (nameOf r, nameOf b, e)
  modify fun s => { s with ruleStats := { s.ruleStats with trimmed, trimSkipped := skipped } }
  if res.removed.isEmpty then return
  let (F', cmap, gmap) := F.dropClauses (res.removed.map (·.clause))
  -- the rules kept, renumbered; clause origins follow
  let mut rmap : Array (Option Nat) := #[]
  let mut rules : Array RuleInfo := #[]
  for R in s.rules do
    match cmap[R.clause]! with
    | some c => rmap := rmap.push (some rules.size); rules := rules.push { R with clause := c }
    | none => rmap := rmap.push none
  let clauseInfo := (Array.range s.clauses.size).filter (cmap[·]!.isSome) |>.map fun c =>
    let ci := s.clauseInfo[c]!
    match ci.origin with
    | .rule k => { ci with origin := .rule (rmap[k]!.get!) }
    | _ => ci
  let goalInfo := (Array.range s.goals.size).filter (gmap[·]!.isSome) |>.map (s.goalInfo[·]!)
  let keep : Std.HashSet Term := F'.groundTypes.foldl (fun h (t, _) => h.insert t) {}
  modify fun s => { s with goals := F'.goals, clauses := F'.clauses, varTypes := F'.varTypes, cases := F'.cases,
                           levelVars := F'.levelVars, groundOrder := s.groundOrder.filter keep.contains,
                           goalInfo, clauseInfo, rules }

/-- 9b-2 (M9_PLAN 6.12, fix A of 6.13): the excluded-middle clause `p ∨ ¬p` of each candidate of the forest
(`Forest.emCandidates`), compiled in the context where its template was first seen, with its free variables under
their static names, as a clause in its scope (global, or local to a goal or case position) with origin `.em k`.
`compileClauseAlong` adds its `Or.elim` elimination clause. A clause local to a goal position gets 9c's `hypPos`.
A candidate whose expression mentions a hypothesis (a proof inside a term), or that does not compile, is left out
with a note. -/
def addEmClauses : CompileM Unit := do
  let s ← get
  let F : Forest := { goals := s.goals, clauses := s.clauses, cases := s.cases, varTypes := s.varTypes,
                      levelVars := s.levelVars }
  for (t, sc) in F.emCandidates do
    let k := (← get).ems.size
    let some (e, lctx, linst, pairs?, lm) := (← get).atomRec[t]? | do
      modify fun s => { s with emLeftOut := s.emLeftOut.push (toString t, "no expression recorded") }
      continue
    let some pairs := pairs? | do
      modify fun s => { s with emLeftOut := s.emLeftOut.push (toString t, "it mentions a hypothesis") }
      continue
    let env := sc.frame F
    let (localOf, caseOf) : Option Nat × Option Nat := match sc with
      | .global => (none, none) | .goal g => (some g, none) | .case j => (none, some j)
    let saved ← get
    try
      withLCtx lctx linst do
        modify fun st => { st with kinds := pairs.foldl (fun m (f, kd) => m.insert f kd) st.kinds,
                                   levelMap := lm }
        let stmt ← preprocess (mkOr e (mkNot e))
        let before := (← get).clauses.size
        let cid ← compileClauseAlong stmt env localOf (.em k) s!"em{k}" [] [] (caseOf := caseOf)
        -- its first case hypothesis is the candidate (with the case's copies for the frame's variables)
        let st ← get
        let some ec := (Array.range st.clauses.size).find? fun c => c ≥ before && st.clauses[c]!.elim == some .or
          | throwError "internal: the excluded-middle clause of {t} has no elimination clause"
        let j := st.clauses[ec]!.cases[0]!
        let cp := st.cases[j]!
        let back : Std.HashMap String Term := cp.frame.foldl (fun m (c, v) => m.insert c (.var v)) {}
        let h1 := st.clauses[cp.hyps[0]!]!.head.subst (back[·]?)
        unless h1 == t do
          throwError "internal: the excluded-middle clause of {t} has the case hypothesis {h1}"
        -- 9c: its hypothesis position (the clause and its elimination clause)
        if let .goal g := sc then
          let hp := F.emHypPos g t
          modify fun st => { st with clauses := (Array.range st.clauses.size).map fun c =>
            let cl := st.clauses[c]!
            if c ≥ before && cl.localOf == some g && cl.caseOf.isNone then { cl with hypPos := some hp } else cl }
        let names := pairs.map fun (_, kd) => match kd with | .eig n | .cvar n => n | _ => ""
        let lps := (collectLevelParams {} e).params.filter lm.contains
        modify fun st => { st with
          kinds := saved.kinds, levelMap := saved.levelMap,
          ems := st.ems.push { p := e, fvars := pairs.map (mkFVar ·.1), names, scope := sc, clause := cid,
                               template := t, levelParams := lps } }
    catch ex =>
      let msg ← ex.toMessageData.toString
      -- an internal error is a bug, never a reason to leave a candidate out
      if (msg.splitOn "internal").length > 1 then
        throwError "solve_by_sat: internal: the excluded-middle clause of {t}: {msg}"
      set { saved with notes := saved.notes.push m!"solve_by_sat: byCases: no excluded-middle clause for {t}: {msg}",
                       emLeftOut := saved.emLeftOut.push (toString t, msg) }

/-- Compile a closed goal and the constants `H` into a clause forest (SPEC §4). -/
def compile (goal : Expr) (H : Array Name) (opts : CompileOptions := {}) (tolerant : Array Name := #[]) :
    MetaM Compiled := do
  if goal.hasFVar then throwError "solve_by_sat: internal: the goal is not closed after revert"
  let goalType ← preprocess goal
  -- 9c-2 (M9_PLAN 6.10): the shape test of each listed principle, once (only with `induction`)
  let mut principles : Array (Name × Name) := #[]
  let mut rejected : Array (Name × String) := #[]
  let mut notes0 : Array MessageData := #[]
  if opts.induction then
    for p in opts.inductionUsing do
      unless (← getEnv).contains p do throwError "solve_by_sat: unknown constant {p} in inductionUsing"
      match ← shapeTest p with
      | .ok T => principles := principles.push (p, T)
      | .error why =>
        rejected := rejected.push (p, why)
        notes0 := notes0.push m!"solve_by_sat: induction: the principle {p} is rejected: {why}"
  -- 10d-fix-2 (M10_PLAN 7.6.1): a constant of `tolerant` (a tagged one) that the compiler rejects is left out with a
  -- note, the compiler's state restored as it was before it; a listed constant that is rejected is an error, as before
  let leftOut ← IO.mkRef (#[] : Array Name)
  let go (H : Array Name) : CompileM Unit := do
    discard <| compileGoal goalType #[] (isRoot := true)
    for c in H do
     let one : CompileM Unit := do
      -- 10d-fix: `getConstVal`, not `getConstInfo`: only the type and the level parameters are read, and
      -- `getConstInfo` waits until a theorem proved in the same file has its proof (Lean 4.36's `Environment.find?`)
      let info ← getConstVal c
      let ty ← preprocess info.type
      if ← isProp ty then
        for path in ← splitPaths ty do
          if isIffEqPath path then
            let shown := s!"{c}." ++ ".".intercalate (path.map Split.suffix)
            discard <| dropIffEqPath shown (compileClauseAlong ty #[] none (.global c) s!"{c}" path info.levelParams)
          else
            discard <| compileClauseAlong ty #[] none (.global c) s!"{c}" path info.levelParams
      else
        -- a data constant (SPEC §6.9): its result type must not be a Sort
        let isSortResult ← resultType ty fun r => pure r.consumeMData.isSort
        if isSortResult then
          compileError m!"{c} is a type former (its result type is a Sort), neither a proof nor a data constant"
        discard <| compileDataClause ty #[] none (.global c) s!"{c}" info.levelParams
          (mkConst c (info.levelParams.map Level.param))
     if tolerant.contains c then
       let saved ← get
       try one
       catch ex =>
         if ex.isInterrupt || ex.isRuntime then throw ex
         let note := m!"solve_by_sat: the tagged constant {c} is left out:\n{ex.toMessageData}"
         set { saved with notes := saved.notes.push note }
         leftOut.modify fun l => if l.contains c then l else l.push c
     else one
    -- 9b (M9_PLAN 5.1): `False.elim`, one global elimination clause with the premise `False`
    if (← get).opts.cases then
      let cid := (← get).clauses.size
      modify fun s => { s with
        clauses := s.clauses.push { name := "False.elim", head := .app "elim:False.elim" #[], vars := #[],
                                    prems := #[], env := #[], localOf := none, elim := some .falso },
        clauseInfo := s.clauseInfo.push { origin := .falseElim } }
      let gid ← compileGoal (mkConst ``False) #[]
      modify fun s => { s with clauses := s.clauses.modify cid fun c => { c with prems := #[gid] } }
  -- pass 1 finds the data clauses; only if there are some, pass 2 adds data positions
  -- (milestone 5, requirement 1: with no data clause every CNF is unchanged)
  let ((), s1) ← (go H).run { opts, principles, notes := notes0 }
  let H ← do let lo ← leftOut.get; pure (H.filter (!lo.contains ·))
  let s ← if s1.dataHeads.isEmpty then pure s1 else
    let keys := s1.dataHeads.foldl (fun h k => h.insert k) ({} : Std.HashSet (String × Nat))
    pure (← (go H).run { dataKeys := some keys, opts, principles, notes := notes0 }).2
  let H ← do let lo ← leftOut.get; pure (H.filter (!lo.contains ·))
  -- 9b-2: the excluded-middle clauses (only with `byCases`), from the candidates of the forest so far
  let s ← if !opts.byCases then pure s else pure (← addEmClauses.run s).2
  -- 9c: the binder each clause local to a goal position comes from (only with `induction`)
  let s := if !opts.induction then s else
    { s with clauses := (Array.range s.clauses.size).map fun c =>
        let cl := s.clauses[c]!
        match s.clauseInfo[c]!.origin with
        | .localHyp g i => if cl.localOf == some g then { cl with hypPos := some i } else cl
        | _ => cl }
  -- 9a-2: the equality rules, after everything else (with `rewrite` off, nothing changes)
  let s ← if !opts.rewrite then pure s else pure (← (addRules H).run s).2
  -- 9a-4: trimming that keeps every proof (only with `rewrite`)
  let s ← if !(opts.rewrite && opts.rewriteTrim) then pure s else pure (← applyTrim.run s).2
  let forest : Forest := { goals := s.goals, clauses := s.clauses, varTypes := s.varTypes,
                           groundTypes := s.groundOrder.map (fun t => (t, s.groundTypes[t]!)),
                           levelVars := s.levelVars, cases := s.cases }
  -- 9b-2: the contradiction rules, last (only with `byContra`): every proposition position gets one, those of the
  -- excluded-middle clauses' and the generated rules' premises included
  let (forest, contras) := if opts.byContra then forest.addContra else (forest, #[])
  let goalInfo := s.goalInfo ++ contras.map fun _ => ({ binders := #[.hyp] } : GoalInfo)
  let clauseInfo := s.clauseInfo ++ contras.flatMap fun (_, _, fg, _) =>
    #[({ origin := .builtin .byContra, steps := #[.binders #[.prem 0]] } : ClauseInfo),
      { origin := .localHyp fg 0, steps := #[.binders #[.prem 0]] }]
  match forest.check with
  | .error e => throwError "solve_by_sat: internal: ill-formed forest: {e}"
  | .ok () => pure ()
  return { forest, goalInfo, clauseInfo, groundExprs := s.groundExprs, ems := s.ems, emLeftOut := s.emLeftOut, contras,
           goalType, notes := s.notes, opts, rules := s.rules, ruleStats := s.ruleStats,
           casesLeftOut := s.casesLeftOut, inductLeftOut := s.inductLeftOut, principlesRejected := rejected,
           inductCovered := s.inductCovered, taggedLeftOut := ← leftOut.get }

end SolveBySat
