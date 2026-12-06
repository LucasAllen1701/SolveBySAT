/-
SolveBySat.Decode: from a model to a checked proof term (SPEC §8).

1. Read the skeleton (`readSkeleton`, pure, in Encode.lean).
2. Replay each node in `MetaM`: introduce the goal position's binders, build the head term
   (constant with fresh level metavariables, or the free variable of the introducing
   node), open its binders as metavariables, unify its conclusion with the target under
   reducible transparency, and replay each child on its premise's metavariable.
3. Ground what unification left open: a clause variable that no equation determines is
   still grounded by the model (SPEC §2.2, "Determined arguments"; §6.8). Its value is read
   from the model's groundness witness `sv`, translated back to an expression (a ground
   term, an eigenvariable of some node, or a position of some node's instantiated target
   or head), and assigned after a type check. See NOTES.md, milestone 2.
4. Instantiate, fail if any metavariable remains, and type-check.
Any failure on a satisfiable CNF is a bug and is reported with the skeleton.
-/
import Lean
import SolveBySat.Compile
import SolveBySat.Encode

namespace SolveBySat

open Lean Meta

structure DState where
  /-- Free variables introduced at each node, by binder index. -/
  nodeFVars : Std.HashMap Nat (Array Expr) := {}
  /-- Metavariables of the clause slots, `(α, static name)`. -/
  slotMVars : Array ((Nat × String) × Expr) := #[]
  /-- Level metavariables of the level-variable slots, `(α, static name)`. -/
  slotLevels : Array ((Nat × String) × Level) := #[]
  /-- The target atom at each node, and the conclusion of its clause. -/
  nodeTarget : Std.HashMap Nat Expr := {}
  nodeHead : Std.HashMap Nat Expr := {}
  /-- The value built at each data node (SPEC §6.9). -/
  nodeValue : Std.HashMap Nat Expr := {}
  /-- 9b: the case position of each case child, and the node each node's goal was entered at (itself,
  unless it is a case child). -/
  caseOfNode : Std.HashMap Nat Nat := {}
  enterOf : Std.HashMap Nat Nat := {}
  /-- 9c: the value of each own binder (data or Prop) of a node's goal position, by binder index: an entering
  node's free variables, a resuming child's parent's values, a re-entry child's parent's before its binder, the
  case's term at it, its own free variables after it. -/
  slotVals : Std.HashMap Nat (Array Expr) := {}
  /-- 9c: the statement `∀ binders, target` of the goal position a node is in, as entered. -/
  stmtOf : Std.HashMap Nat Expr := {}
  /-- 9c: the parent of each case child, the minor premise's shape and the binder index for a re-entry child, and
  a re-entry child's minor binders (fields and hypotheses), fields and case term. -/
  parentOf : Std.HashMap Nat Nat := {}
  pending : Std.HashMap Nat (AltShape × Nat) := {}
  reFVars : Std.HashMap Nat (Array Expr) := {}
  fieldVals : Std.HashMap Nat (Array Expr) := {}
  caseTermOf : Std.HashMap Nat Expr := {}
  /-- 9b-2: the parent of every node; for the premise child π of a `¬tgt(g)` hypothesis, the node α it resumes
  (the parent of the hypothesis's introducer). -/
  parentAll : Std.HashMap Nat Nat := {}
  contraOf : Std.HashMap Nat Nat := {}
  /-- 9b-2 (only with excluded-middle clauses): the value of each static variable of a node's goal frame (`vals`)
  and of its clause's frame (`cvals`), so that an excluded-middle clause's candidate is instantiated at its
  introducer. -/
  vals : Std.HashMap Nat (Std.HashMap String Expr) := {}
  cvals : Std.HashMap Nat (Std.HashMap String Expr) := {}

abbrev DecodeM := StateRefT DState MetaM

/-- Follow a template path through an instantiated expression (see `decompose`), into
universe levels where the path continues there. -/
def navigatePiece (e : Expr) (path : Array Nat) (atom : Bool := true) : MetaM Piece := do
  let mut cur := Piece.expr (← instantiateMVars e)
  let mut first := atom
  for i in path do
    match cur with
    | .expr e =>
      match decompose e (atom := first) with
      | .error msg => throwError "cannot follow template path {path} into {e}: {msg}"
      | .ok (_, pieces) =>
        let some p := pieces[i]? | throwError "template path {path} leaves {e}"
        cur := p
    | .level l =>
      let l ← instantiateLevelMVars l
      let kids := match l with
        | .succ a => #[a]
        | .max a b | .imax a b => #[a, b]
        | _ => #[]
      let some k := kids[i]? | throwError "template path {path} leaves the level {l}"
      cur := .level k
    first := false
  return cur

def navigate (e : Expr) (path : Array Nat) (atom : Bool := true) : MetaM Expr := do
  match ← navigatePiece e path atom with
  | .expr x => return x
  | .level _ => throwError "template path {path} ends in a universe level"

def navigateLevel (e : Expr) (path : Array Nat) : MetaM Level := do
  match ← navigatePiece e path with
  | .level l => return l
  | .expr x => throwError "template path {path} ends in the term {x}, not a level"

/-- A ground level template as a level (`lvl:param:p` is a universe parameter of the goal). -/
partial def termToLevel? : Term → Option Level
  | .app "lvl:zero" #[] => some .zero
  | .app "lvl:succ" #[a] => (termToLevel? a).map .succ
  | .app "lvl:max" #[a, b] => do return .max (← termToLevel? a) (← termToLevel? b)
  | .app "lvl:imax" #[a, b] => do return .imax (← termToLevel? a) (← termToLevel? b)
  | .app s #[] => if s.startsWith "lvl:param:" then some (.param (s.drop 10).toString.toName) else none
  | _ => none

/-- Replay a built-in connective rule (SPEC §4.2 table) on the target `tgt`. Returns the
proof term and the metavariable of each premise, in premise order. -/
def replayBuiltin (k : Builtin) (tgt : Expr) (a : Nat) (vars : Array String) : DecodeM (Expr × Array Expr) := do
  let tgt := tgt.consumeMData
  let bad {α} : DecodeM α := throwError "node {a}: built-in rule {repr k} does not fit the target {tgt}"
  match k with
  | .andIntro =>
    let some (A, B) := binApp? ``And tgt | bad
    let pa ← mkFreshExprMVar A
    let pb ← mkFreshExprMVar B
    return (mkApp4 (mkConst ``And.intro) A B pa pb, #[pa, pb])
  | .orInl =>
    let some (A, B) := binApp? ``Or tgt | bad
    let pa ← mkFreshExprMVar A
    return (mkApp3 (mkConst ``Or.inl) A B pa, #[pa])
  | .orInr =>
    let some (A, B) := binApp? ``Or tgt | bad
    let pb ← mkFreshExprMVar B
    return (mkApp3 (mkConst ``Or.inr) A B pb, #[pb])
  | .iffIntro =>
    let some (A, B) := binApp? ``Iff tgt | bad
    let h1 ← mkFreshExprMVar (← mkArrow A B)
    let h2 ← mkFreshExprMVar (← mkArrow B A)
    return (mkApp4 (mkConst ``Iff.intro) A B h1 h2, #[h1, h2])
  | .trueIntro =>
    unless tgt.isConstOf ``True do bad
    return (mkConst ``True.intro, #[])
  | .byContra =>
    -- 9b-2: `@Classical.byContradiction : ∀ {p : Prop}, (¬p → False) → p`; the premise is the position F_g, whose
    -- one binder is `¬tgt` (unfolded, SPEC 4.1)
    let pm ← mkFreshExprMVar (← mkArrow (← mkArrow tgt (mkConst ``False)) (mkConst ``False))
    return (mkApp2 (mkConst ``Classical.byContradiction) tgt pm, #[pm])
  | .existsIntro =>
    unless tgt.isAppOfArity ``Exists 2 do bad
    let .const _ us := tgt.getAppFn | bad
    let α := tgt.appFn!.appArg!
    let p := tgt.appArg!
    let w ← mkFreshExprMVar α
    let some b := vars[0]? | bad
    modify fun s => { s with slotMVars := s.slotMVars.push ((a, b), w) }
    let h ← mkFreshExprMVar (p.beta #[w])
    return (mkApp4 (mkConst ``Exists.intro us) α p w h, #[h])

/-- Build the proof (or, for a data clause, the value) of node `a`'s clause: its head term
(a constant with fresh level metavariables, or the free variable of the introducing node),
then the clause's recipe (open binders, project out of `∧`, apply `↔`). Returns the term,
its type (the clause's head, instantiated), the premise metavariables, and the
metavariables of the clause's variables by static name. -/
def instantiateClause (C : Compiled) (n : SkelNode) : DecodeM (Expr × Expr × Array Expr × Std.HashMap String Expr) := do
  let a := n.node
  let cinfo := C.clauseInfo[n.clause]!
  let cl := C.forest.clauses[n.clause]!
  let head ← match cinfo.origin with
    | .localHyp _ idx => do
      let some γ := n.intro | throwError "node {a} applies a local clause but has no introducing node"
      -- 9b: the introducer of a local hypothesis entered its goal position (fix 2 of M9_PLAN 6.5); 9c: or
      -- re-entered it at a binder before the hypothesis's
      if let some j := (← get).caseOfNode[γ]? then
        let ok : Bool := match C.forest.cases[j]!.reentry with
          | some r => decide (C.forest.eigIndex r.goal r.binder < idx)
          | none => false
        unless ok do throwError "node {a}: the introducing node {γ} of the local clause {cl.name} resumes its goal"
        let some vs := (← get).slotVals[γ]? | throwError "introducing node {γ} of node {a} was not replayed"
        let some h := vs[idx]? | throwError "node {a}: introducing node {γ} has no binder {idx}"
        pure h
      else
      let some fs := (← get).nodeFVars[γ]? | throwError "introducing node {γ} of node {a} was not replayed"
      let some h := fs[idx]? | throwError "node {a}: introducing node {γ} has no binder {idx}"
      pure h
    | .indHyp j idx | .minorHyp j idx => do
      -- 9c: the re-entry child's induction hypothesis; 9c-2: or its case hypothesis (a minor binder too)
      let some γ := n.intro | throwError "node {a} applies an induction hypothesis but has no introducing node"
      unless (← get).caseOfNode[γ]? == some j do
        throwError "node {a}: the introducing node {γ} of {cl.name} is not a case child of its case position"
      let some fs := (← get).reFVars[γ]? | throwError "introducing node {γ} of node {a} was not replayed"
      let some h := fs[idx]? | throwError "node {a}: re-entry child {γ} has no binder {idx}"
      pure h
    | .induct .. => throwError "internal: an induction clause has no head term"
    | .caseHyp j idx => do
      -- 9b: the case child's free variable
      let some γ := n.intro | throwError "node {a} applies a case hypothesis but has no introducing node"
      unless (← get).caseOfNode[γ]? == some j do
        throwError "node {a}: the introducing node {γ} of {cl.name} is not a case child of its case position"
      let some fs := (← get).nodeFVars[γ]? | throwError "introducing node {γ} of node {a} was not replayed"
      let some h := fs[idx]? | throwError "node {a}: case child {γ} has no binder {idx}"
      pure h
    | .falseElim => throwError "internal: False.elim has no head term"
    | .global c => do
      let info ← getConstInfo c
      let us ← info.levelParams.mapM fun _ => mkFreshLevelMVar
      for (v, u) in cinfo.levelVars.zip us.toArray do
        modify fun s => { s with slotLevels := s.slotLevels.push ((a, v), u) }
      pure (mkConst c us)
    | .builtin _ => throwError "internal: a built-in rule has no head term"
    | .rule _ => pure default
    | .em k => do
      -- 9b-2: `Classical.em p₀`, with p₀ the candidate at its introducer's values (the mutation check: `¬p₀`)
      let some info := C.ems[k]? | throwError "internal: no excluded-middle clause {k}"
      let vs : Array Expr ← if info.names.isEmpty then pure #[] else do
        let some γ := n.intro | throwError "node {a} applies {cl.name} but has no introducing node"
        let some V := (← get).vals[γ]? | throwError "node {a}: no values at the introducing node {γ} of {cl.name}"
        info.names.mapM fun (v : String) => match V[v]? with
          | some x => pure x
          | none => throwError "node {a}: {v} has no value at the introducing node {γ} of {cl.name}"
      -- the universe parameters that are level variables of the forest: fresh level metavariables, fixed by the
      -- values' types (`check`), before the values go in (their own universe parameters are the goal's)
      let us ← info.levelParams.mapM fun _ => mkFreshLevelMVar
      let p₀ := (info.p.instantiateLevelParams info.levelParams.toList us.toList).replaceFVars info.fvars vs
      unless us.isEmpty do check p₀
      pure (mkApp (mkConst ``Classical.em) (if C.opts.emMutant then mkNot p₀ else p₀))
  -- the statement as compiled: a constant's type is preprocessed (levels normalised with
  -- its own parameter names) before its parameters become level metavariables
  let (head, T₀) ← match cinfo.origin with
    | .global c => do
      let info ← getConstInfo c
      let .const _ us := head | throwError "internal: constant expected"
      pure (head, (← preprocess info.type).instantiateLevelParams info.levelParams us)
    | .rule k => do
      -- 9a-2: the stored proof and statement, at fresh level metavariables, applied to the root's
      -- free variables for a rule local to the root
      let some R := C.rules[k]? | throwError "internal: no equality rule {k}"
      let us ← R.levelParams.mapM fun _ => mkFreshLevelMVar
      for (v, u) in cinfo.levelVars.zip us.toArray do
        modify fun s => { s with slotLevels := s.slotLevels.push ((a, v), u) }
      let mut pf := R.proof.instantiateLevelParams R.levelParams us
      let mut st := R.stmt.instantiateLevelParams R.levelParams us
      if R.rootLocal then
        let some γ := n.intro | throwError "node {a} applies a rule local to the root but has no introducing node"
        let some fs := (← get).nodeFVars[γ]? | throwError "introducing node {γ} of node {a} was not replayed"
        pf := pf.beta fs
        st ← instantiateForall st fs
      -- the proof must prove the clause the encoder used (it does by construction, checked at
      -- compile time; the context mutation of M9_PLAN 3.2 breaks it)
      unless ← isDefEq (← inferType pf) st do
        throwError "node {a}: the proof of the rule {R.name} does not prove its statement {st}"
      pure (pf, st)
    | _ => do pure (head, ← preprocess (← inferType head))
  let mut T := T₀
  let mut e := head
  let mut prems : Array (Option Expr) := Array.replicate cl.prems.size none
  let mut vmap : Std.HashMap String Expr := {}
  for st in cinfo.steps do
    match st with
    | .binders uses =>
      let (mvs, _, body) ← forallMetaTelescopeReducing T (some uses.size)
      unless mvs.size == uses.size do throwError "clause {cl.name} has fewer than {uses.size} binders here"
      e := mkAppN e mvs
      T := body
      for (u, mv) in uses.zip mvs do
        match u with
        | .static b =>
          modify fun s => { s with slotMVars := s.slotMVars.push ((a, b), mv) }
          vmap := vmap.insert b mv
        | .prem j =>
          -- a premise is filled only by its child. The clause's head may mention the premise
          -- (a proof inside a term, compiled to `⟨proof⟩`), and unifying it with the target
          -- would otherwise assign the premise to the target's proof before the child is
          -- replayed. As synthetic opaque, it is compared by proof irrelevance instead, which
          -- still unifies its type. (Full run of 7b, `List.getLast_eq_head_reverse`.)
          mv.mvarId!.setKind .syntheticOpaque
          prems := prems.set! j (some mv)
        | .hyp => throwError "internal: a clause binder marked as a hypothesis"
    | .andLeft | .andRight =>
      let some (A, B) := binApp? ``And T | throwError "clause {cl.name}: {T} is not a conjunction"
      let left := st matches .andLeft
      e := mkApp3 (mkConst (if left then ``And.left else ``And.right)) A B e
      T := if left then A else B
    | .iffMp j | .iffMpr j =>
      let some (A, B) := binApp? ``Iff T | throwError "clause {cl.name}: {T} is not an iff"
      let mp := st matches .iffMp _
      let p ← mkFreshExprMVar (if mp then A else B) (kind := .syntheticOpaque)
      e := mkApp4 (mkConst (if mp then ``Iff.mp else ``Iff.mpr)) A B e p
      T := if mp then B else A
      prems := prems.set! j (some p)
    | .propEq | .propEqSymm =>
      -- M9_PLAN 2.1: `propext : (A ↔ B) → A = B` (`{a b : Prop}`), and `Eq.symm` of it
      -- (`Eq.symm.{u} {α : Sort u} {a b : α}`, here at `α := Prop`, `u := 1`)
      let some (A, B) := binApp? ``Iff T | throwError "clause {cl.name}: {T} is not an iff"
      let pe := mkApp3 (mkConst ``propext) A B e
      if st == .propEq then
        e := pe
        T := mkPropEq A B
      else
        e := mkApp4 (mkConst ``Eq.symm [Level.one]) (mkSort Level.zero) A B pe
        T := mkPropEq B A
  let premMVs ← prems.mapIdxM fun j p? => match p? with
    | some p => pure p
    | none => throwError "clause {cl.name}: premise {j} was never opened"
  return (e, T, premMVs, vmap)

mutual
/-- Replay the children of node `a`: each premise on its metavariable, and each data
position that has a child on the metavariable of its variable. -/
partial def replayChildren (C : Compiled) (sk : Array SkelNode) (a : Nat) (prems : Array Expr)
    (vmap : Std.HashMap String Expr) : DecodeM Unit := do
  let n := sk[a]!
  let cl := C.forest.clauses[n.clause]!
  for h : j in [0:prems.size] do
    let some β := n.children[j]? | throwError "node {a} has no child for premise {j}"
    replay C sk β prems[j].mvarId!
  for ((b, _), β?) in cl.dataPos.zip n.dataChildren do
    let some β := β? | continue
    let some mv := vmap[b]? | throwError "node {a}: no metavariable for the built variable {b}"
    replayData C sk β mv

/-- 9a-2: match a rule's head against the target syntactically, application by application,
assigning the rule's metavariables to the subterms the template match gives; a pair that is not
two applications of the same shape is left to `isDefEq`. Without it, `isDefEq` may solve
`Nat.succ ?a =?= Nat.succ (a + 0)` by `?a := a` (Nat offset arithmetic), a defeq but different
assignment that the children's heads, matched at the template level, no longer fit. -/
partial def synMatch (p t : Expr) : MetaM Unit := do
  let p ← instantiateMVars p
  let t ← instantiateMVars t
  if p.isMVar then discard <| isDefEq p t; return
  match p, t with
  | .app f a, .app g b =>
    if p.getAppNumArgs == t.getAppNumArgs then
      synMatch f g
      synMatch a b
  | _, _ => pure ()

/-- Replay a proof node on the metavariable `m` of its goal. A node that enters its goal position
introduces the position's binders; a case child (9b) introduces its case position's eigenvariable and
hypothesis instead, and resumes its parent's target. -/
partial def replay (C : Compiled) (sk : Array SkelNode) (a : Nat) (m : MVarId) : DecodeM Unit := do
  let n := sk[a]!
  let ginfo := C.goalInfo[n.goal]!
  let cinfo := C.clauseInfo[n.clause]!
  let cl := C.forest.clauses[n.clause]!
  let st0 ← get
  let reentry := match st0.caseOfNode[a]? with
    | some j => C.forest.cases[j]!.reentry.isSome
    | none => false
  -- 9b-2: the premise child of a ¬tgt(g) hypothesis resumes g at α: no binders, α's values and statement
  let contraα := st0.contraOf[a]?
  -- 9c: the statement as entered (an entering node's goal before its binders; a case child's parent's)
  unless st0.caseOfNode.contains a do
    match contraα with
    | some α => modify fun s => { s with stmtOf := s.stmtOf.insert a ((s.stmtOf[α]?).getD default) }
    | none =>
      let S ← instantiateMVars (← m.getType)
      modify fun s => { s with stmtOf := s.stmtOf.insert a S }
  let nb := match st0.caseOfNode[a]?, st0.pending[a]? with
    | some _, some (sh, ib) => sh.nb + (ginfo.binders.size - ib - 1)
    | some j, none => C.forest.cases[j]!.eig.size + 1
    | none, _ => if contraα.isSome then 0 else ginfo.binders.size
  let (fvs, m') ← m.introN nb
  modify fun s => { s with nodeFVars := s.nodeFVars.insert a (fvs.map mkFVar) }
  -- 9c: the values of the goal position's own binders at this node
  match st0.caseOfNode[a]?, st0.parentOf[a]? with
  | none, _ =>
    match contraα with
    | some α => modify fun s => { s with slotVals := s.slotVals.insert a ((s.slotVals[α]?).getD #[]) }
    | none => modify fun s => { s with slotVals := s.slotVals.insert a (fvs.map mkFVar) }
  | some _, some p =>
    let pv := ((← get).slotVals[p]?).getD #[]
    if reentry then
      let some (sh, ib) := st0.pending[a]? | throwError "node {a}: re-entry child without its minor premise"
      let ys := (fvs.extract 0 sh.nb).map mkFVar
      let afters := (fvs.extract sh.nb fvs.size).map mkFVar
      let fields := sh.fieldIdx.map (ys[·]!)
      -- 9c-2: the case term over the fields and the case hypotheses (9c: the fields)
      let t := (sh.tAbs.beta (sh.nonIH.map (ys[·]!))).headBeta
      modify fun s => { s with slotVals := s.slotVals.insert a ((pv.extract 0 ib).push t ++ afters),
                               reFVars := s.reFVars.insert a ys, fieldVals := s.fieldVals.insert a fields,
                               caseTermOf := s.caseTermOf.insert a t }
    else modify fun s => { s with slotVals := s.slotVals.insert a pv }
  | some _, none => throwError "node {a}: case child without a parent"
  -- 9b-2: the values of the goal frame's static variables at this node (only with excluded-middle clauses)
  if !C.ems.isEmpty then
    let st ← get
    let gpos := C.forest.goals[n.goal]!
    let own : Std.HashMap String Expr := Id.run do
      let mut m := {}
      let vs := (st.slotVals[a]?).getD #[]
      for h : i in [0:ginfo.binders.size] do
        if let .static b := ginfo.binders[i] then
          if let some x := vs[i]? then m := m.insert b x
      return m
    let V : Std.HashMap String Expr ← match contraα, st.caseOfNode[a]?, st.parentAll[a]? with
      | some α, _, _ => pure ((st.vals[α]?).getD {})
      | none, some j, some p =>
        let cp := C.forest.cases[j]!
        let mut V := (st.vals[p]?).getD {}
        if cp.reentry.isSome then
          V := own.fold (fun m k v => m.insert k v) V
          let fs := (st.fieldVals[a]?).getD #[]
          for h : i in [0:cp.eig.size] do
            if let some x := fs[i]? then V := V.insert cp.eig[i] x
        else
          let CV := (st.cvals[p]?).getD {}
          for (c, v) in cp.frame do
            if let some x := CV[v]? then V := V.insert c x
          if let some x := cp.eig[0]? then V := V.insert x (mkFVar fvs[0]!)
        pure V
      | none, none, some p =>
        let CV := (st.cvals[p]?).getD {}
        let V := gpos.env.foldl (fun m v => match CV[v]? with | some x => m.insert v x | none => m) {}
        pure (own.fold (fun m k v => m.insert k v) V)
      | _, _, _ => pure own
    modify fun s => { s with vals := s.vals.insert a V }
  let (prems, vmap, caseMVs) ← m'.withContext do
    let tgt ← instantiateMVars (← m'.getType)
    -- 9b (M9_PLAN 5.1): an elimination clause, with the current target as motive
    if let some kind := cl.elim then
      modify fun s => { s with nodeTarget := s.nodeTarget.insert a tgt, nodeHead := s.nodeHead.insert a tgt }
      if kind == .falso then
        let pm ← mkFreshExprMVar (mkConst ``False) (kind := .syntheticOpaque)
        m'.assign (mkApp2 (mkConst ``False.elim [Level.zero]) tgt pm)
        return (#[pm], ({} : Std.HashMap String Expr), #[])
      if kind == .induct then
        -- 9c (M9_PLAN 6.8): the eliminator, with the motive `fun b => ∀ (binders after b), target` read from the
        -- statement as entered under this node's values before b, the binder as its major premise, then this
        -- node's values of the binders after b
        let .induct _ ib elimName := cinfo.origin | throwError "internal: induction clause without its origin"
        let st ← get
        let some vals := st.slotVals[a]? | throwError "node {a}: no binder values"
        let some S0 := st.stmtOf[a]? | throwError "node {a}: no statement"
        let mut S := S0
        for k in [0:ib] do
          match S with
          | .forallE _ _ b _ => S := b.instantiate1 vals[k]!
          | _ => throwError "node {a}: the statement {S0} has fewer than {ib + 1} binders"
        let .forallE bn bd bb bi := S | throwError "node {a}: the statement {S0} has no binder {ib}"
        let motive := Expr.lam bn bd bb bi
        let major := vals[ib]!
        unless major.isFVar do throwError "node {a}: {cl.name} applies where its binder holds {major}, not a variable"
        let T := (← whnfR (← inferType major)).getAppFn.constName!
        -- 9c-2: a listed principle (M9_PLAN 6.10): any number of minors, its parameters determined by unification
        let listed := C.opts.inductionUsing.contains elimName
        let (app, mot, alts) ← openElim elimName T major (listed := listed)
        let shapes ← analyzeAlts mot alts (listed := listed) (proofFields := C.opts.inductionProofFields)
        unless ← isDefEq (← inferType mot) (← inferType motive) do throwError "node {a}: the motive does not fit {elimName}"
        mot.mvarId!.assign motive
        let mut e ← instantiateMVars app
        for k in [ib + 1:vals.size] do e := mkApp e vals[k]!
        unless ← isDefEq (← inferType e) tgt do
          throwError "node {a}: {cl.name} proves {← inferType e}, not the target {tgt}"
        for alt in alts do alt.mvarId!.setKind .syntheticOpaque
        m'.assign e
        unless alts.size == n.caseChildren.size do throwError "node {a}: {alts.size} minor premises"
        for (β, sh) in n.caseChildren.zip shapes do
          modify fun s => { s with pending := s.pending.insert β (sh, ib), parentOf := s.parentOf.insert β a,
                                   stmtOf := s.stmtOf.insert β S0 }
        return (#[], ({} : Std.HashMap String Expr), alts)
      let (e, T, prems, vmap) ← instantiateClause C n
      let T := (← instantiateMVars T).consumeMData
      if kind == .or then
        let some (A, B) := binApp? ``Or T | throwError "node {a}: {cl.name} proves {T}, not a disjunction"
        let m1 ← mkFreshExprMVar (← mkArrow A tgt) (kind := .syntheticOpaque)
        let m2 ← mkFreshExprMVar (← mkArrow B tgt) (kind := .syntheticOpaque)
        m'.assign (mkAppN (mkConst ``Or.elim) #[A, B, tgt, e, m1, m2])
        return (prems, vmap, #[m1, m2])
      else
        unless T.isAppOfArity ``Exists 2 do throwError "node {a}: {cl.name} proves {T}, not an existential"
        let .const _ us := T.getAppFn | throwError "node {a}: {T} is not an existential"
        let α := T.appFn!.appArg!
        let p := T.appArg!
        let bodyTy ← withLocalDeclD `x α fun x => do mkForallFVars #[x] (← mkArrow (p.beta #[x]).headBeta tgt)
        let mx ← mkFreshExprMVar bodyTy (kind := .syntheticOpaque)
        m'.assign (mkAppN (mkConst ``Exists.elim us) #[α, p, tgt, e, mx])
        return (prems, vmap, #[mx])
    if let .builtin k := cinfo.origin then
      let (pf, prems) ← replayBuiltin k tgt a cl.vars
      m'.assign pf
      modify fun s => { s with nodeTarget := s.nodeTarget.insert a tgt, nodeHead := s.nodeHead.insert a tgt }
      -- the witness of `Exists.intro` is the only variable of a built-in rule
      let st ← get
      let vmap := cl.vars.foldl (fun (m : Std.HashMap String Expr) b =>
        match st.slotMVars.find? (·.1 == (a, b)) with
        | some (_, mv) => m.insert b mv
        | none => m) {}
      return (prems, vmap, #[])
    let (e, T, prems, vmap) ← instantiateClause C n
    if cinfo.origin matches .rule _ then withTransparency .reducible (synMatch T tgt)
    unless ← withTransparency .reducible (isDefEq T tgt) do
      throwError "node {a}: the head {T} of {cl.name} does not unify with the target {tgt}"
    m'.assign e
    modify fun s => { s with nodeTarget := s.nodeTarget.insert a tgt, nodeHead := s.nodeHead.insert a T }
    return (prems, vmap, #[])
  -- 9b-2: the values of the clause frame at this node: its variables, and its Env from its introducer
  if !C.ems.isEmpty then
    let st ← get
    let src : Option Nat := if cl.builtin then some a else if cl.isGlobal then none else n.intro
    let IV := match src with | some γ => (st.vals[γ]?).getD {} | none => {}
    let CV := cl.env.foldl (fun m v => match IV[v]? with | some x => m.insert v x | none => m) vmap
    modify fun s => { s with cvals := s.cvals.insert a CV }
  replayChildren C sk a prems vmap
  -- 9b: the case children, on the case bodies
  unless caseMVs.size == n.caseChildren.size do
    throwError "node {a}: {cl.name} has {caseMVs.size} cases but {n.caseChildren.size} case children"
  for (β, mv) in n.caseChildren.zip caseMVs do
    replay C sk β mv.mvarId!

/-- Replay a data node (SPEC §6.9) that builds the value of the variable metavariable `mv`:
apply the data clause, unify its result type with the variable's type and its value with
the variable. -/
partial def replayData (C : Compiled) (sk : Array SkelNode) (a : Nat) (mv : Expr) : DecodeM Unit := do
  let n := sk[a]!
  let cl := C.forest.clauses[n.clause]!
  unless C.clauseInfo[n.clause]!.isData do
    throwError "node {a} is on a data position but applies {cl.name}, which is not a data clause"
  modify fun s => { s with nodeFVars := s.nodeFVars.insert a #[] }
  let (prems, vmap) ← mv.mvarId!.withContext do
    let tgt ← instantiateMVars (← inferType mv)
    let (e, T, prems, vmap) ← instantiateClause C n
    unless ← withTransparency .reducible (isDefEq T tgt) do
      throwError "node {a}: the result type {T} of {cl.name} does not unify with the type {tgt}"
    unless ← isDefEq mv e do
      throwError "node {a}: the value {e} built by {cl.name} does not unify with {← instantiateMVars mv}"
    modify fun s => { s with nodeTarget := s.nodeTarget.insert a tgt, nodeHead := s.nodeHead.insert a T,
                             nodeValue := s.nodeValue.insert a e }
    return (prems, vmap)
  replayChildren C sk a prems vmap
end

/-- Paths (from the atom) at which the template `tmpl` has the subterm `t`. -/
partial def occurrences (t tmpl : Term) : Array (Array Nat) :=
  go tmpl #[] (top := true)
where
  go (u : Term) (path : Array Nat) (top : Bool) : Array (Array Nat) :=
    let here := if !top && u == t then #[path] else #[]
    let args := u.args
    (Array.range args.size).foldl (fun acc i => acc ++ go args[i]! (path.push i) false) here

/-- The possible expressions of a grounding candidate, read from the replayed nodes. A
ground term uses its closed representative if it has one; otherwise (it contains a proof
that mentions a hypothesis, or a variable bound around it) every occurrence of the term
in a replayed target or head is offered, and the caller keeps the first one that is in
scope and well typed. Proofs are irrelevant, so any occurrence is a correct value. -/
def candidateExprs (C : Compiled) (sk : Array SkelNode) (o : Obj) : DecodeM (Array Expr) := do
  match o with
  | .ground t =>
    if let some e := C.groundExprs[t]? then return #[e]
    let st ← get
    let mut out := #[]
    for n in sk do
      let sides := #[(C.forest.goals[n.goal]!.tgt, st.nodeTarget[n.node]?),
                     (C.forest.clauses[n.clause]!.head, st.nodeHead[n.node]?)]
      for (tmpl, base?) in sides do
        let some base := base? | continue
        for path in occurrences t tmpl do
          let v ← navigate base path
          unless v.hasLooseBVars do out := out.push v
    if out.isEmpty then throwError "the ground term {t} occurs in no replayed node"
    return out
  | .slot β _ b =>
    let some _ := sk[β]? | throwError "candidate {repr o} is at an unused node"
    let st ← get
    -- 9b: the eigenvariable of a case position, at its case child
    if let some j := st.caseOfNode[β]? then
      if let some k := C.forest.cases[j]!.eig.idxOf? b then
        -- 9c: a field of a re-entry position
        if C.forest.cases[j]!.reentry.isSome then
          let some fs := st.fieldVals[β]? | throwError "node {β} was not replayed"
          return #[fs[k]!]
        let some fs := st.nodeFVars[β]? | throwError "node {β} was not replayed"
        return #[fs[0]!]
    -- 9c: with re-entry positions, a goal position's binder has the value it has at β
    if C.forest.cases.any (·.reentry.isSome) then
      let some n := sk[β]? | throwError "candidate {repr o}: node {β} is unused"
      let some idx := C.goalInfo[n.goal]!.binders.findIdx? (· == .static b)
        | throwError "candidate {repr o}: {b} is not a binder of the goal position of node {β}"
      let some vs := st.slotVals[β]? | throwError "node {β} was not replayed"
      return #[vs[idx]!]
    -- an eigenvariable of a goal position: at the node that entered it (a case child keeps its values)
    let γ := (st.enterOf[β]?).getD β
    let some n := sk[γ]? | throwError "candidate {repr o}: node {γ} is unused"
    let some idx := C.goalInfo[n.goal]!.binders.findIdx? (· == .static b)
      | throwError "candidate {repr o}: {b} is not a binder of the goal position of node {γ}"
    let some fs := st.nodeFVars[γ]? | throwError "node {γ} was not replayed"
    return #[fs[idx]!]
  | .rigid β side tid path _ _ =>
    let st ← get
    -- 9c: a position of a re-entry position's term (template `G + j`)
    if side == .goal && tid ≥ C.forest.goals.size then
      let some t := st.caseTermOf[β]? | throwError "candidate {repr o} is at a node that is not a re-entry child"
      return #[← navigate t path (atom := false)]
    let base := match side with
      | .goal => st.nodeTarget[β]?
      | .clause => st.nodeHead[β]?
    let some base := base | throwError "candidate {repr o} is at a node that was not replayed"
    return #[← navigate base path]
  | .trigid .. => throwError "internal: a type-template object is never a grounding candidate"
  | .value β _ path _ _ =>
    let some v := (← get).nodeValue[β]? | throwError "value candidate {repr o} is at a node that built nothing"
    return #[← navigate v path (atom := false)]

/-- Prefix of the error for a decoder failure caused by a grounding candidate whose type,
or whose variable's type, the encoder could not compile ("unknown"): no typing clause
constrained that pair (SPEC §6.8; NOTES.md, milestone 4). Not reported as a bug. -/
def limitationPrefix : String := "solve_by_sat: documented limitation"

/-- Assign every clause-variable metavariable that unification left open, from the
model's groundness witnesses. Repeats until nothing changes: a candidate's value may
itself contain open metavariables (another grounded variable), which a later round
assigns; the rank order of the model makes this terminate. Level variables are grounded
the same way from level candidates. -/
def groundOpen (C : Compiled) (E : Encoding) (sk : Array SkelNode) (model : Array Bool) : DecodeM Unit := do
  let mut progress := true
  while progress do
    progress := false
    for ((a, b), mv) in (← get).slotMVars do
      if ← mv.mvarId!.isAssigned then continue
      let c := sk[a]!.clause
      let some cands := E.sv[(a, c, b)]? | throwError "no groundness witnesses for {b} at node {a}"
      let some (o, _, typed) := cands.find? fun (_, sv, _) => BLit.eval model sv
        | throwError "no true groundness witness for {b} at node {a}"
      let vs ← candidateExprs C sk o
      let mut done := false
      let mut lastErr : MessageData := m!""
      for v in vs do
        let v ← instantiateMVars v
        if v.getAppFn.isMVar && v.getAppFn == mv then continue
        -- in the variable's own local context, so its scope is what the unifier checks
        let saved ← (Meta.saveState : MetaM _)
        try
          mv.mvarId!.withContext do
            let mty ← inferType mv
            let vty ← try inferType v catch _ =>
              throwError "grounding of {b} at node {a} to {v} mentions a variable out of its scope"
            unless ← isDefEq mty vty do
              throwError "ill-typed grounding of {b} at node {a}: the model gives {v} : {vty}, the variable has type {mty}"
            unless ← isDefEq mv v do
              throwError "grounding of {b} at node {a} to {v} was rejected by the unifier (scope or occurs)"
          done := true
          break
        catch ex =>
          (saved.restore : MetaM Unit)
          lastErr := ex.toMessageData
      if done then progress := true
      else if !vs.isEmpty && !(← mv.mvarId!.isAssigned) then
        unless (vs.any fun v => v.getAppFn == mv) do
          if typed then throwError lastErr
          throwError "{limitationPrefix} (NOTES.md, milestone 4): the model grounds {b} at node {a} \
            to a candidate whose type, or the variable's type, is unknown to the encoder, so no \
            typing clause applied to the pair; Lean rejects it: {lastErr}"
    for ((a, v), u) in (← get).slotLevels do
      let u ← instantiateLevelMVars u
      unless u.hasMVar do continue
      let c := sk[a]!.clause
      let some cands := E.sv[(a, c, v)]? | throwError "no groundness witnesses for level {v} at node {a}"
      let some (o, _, _) := cands.find? fun (_, sv, _) => BLit.eval model sv
        | throwError "no true groundness witness for level {v} at node {a}"
      let l ← match o with
        | .ground t => match termToLevel? t with
          | some l => pure l
          | none => throwError "level candidate {t} is not a level"
        | .rigid β side _ path _ _ =>
          let st ← get
          let some base := (match side with | .goal => st.nodeTarget[β]? | .clause => st.nodeHead[β]?)
            | throwError "level candidate {repr o} is at a node that was not replayed"
          navigateLevel base path
        | _ => throwError "level candidate {repr o} is not a level object"
      let l ← instantiateLevelMVars l
      if l == u then continue
      unless ← isLevelDefEq u l do
        throwError "grounding of level {v} at node {a} to {l} was rejected"
      progress := true

/-- Decode a model into a proof of the preprocessed goal type.

The unifier runs with the approximations a tactic gets from the elaborator (`foApprox`,
`ctxApprox`), whatever the caller's configuration. Without `ctxApprox`, a clause variable
created under a hypothesis that a node introduced cannot be the value of a variable from
outside that node, even when its own value will be in scope (and the encoder's scope
clauses, SPEC §6.7, say it will). The decoder then failed on a satisfiable CNF when called
from a bare `MetaM`, as the evaluation harness does, but not from the tactic. (Full run of
7b, `Nat.pred_eq_self_iff`; see NOTES.md.) -/
def decode (C : Compiled) (E : Encoding) (model : Array Bool) : MetaM Expr :=
  withConfig (fun c => { c with foApprox := true, ctxApprox := true }) do
  let sk ← match readSkeleton C.forest E.vars model with
    | .ok sk => pure sk
    | .error e => throwError "solve_by_sat: decoder failed on a satisfiable CNF (bug): {e}"
  let shown := renderSkeleton C.forest sk 0
  try
    let root ← mkFreshExprMVar C.goalType
    let go : DecodeM Expr := do
      -- 9b: the case children and the node each goal was entered at
      for n in sk do
        let cl := C.forest.clauses[n.clause]!
        for (j, β) in cl.cases.zip n.caseChildren do
          modify fun s => { s with caseOfNode := s.caseOfNode.insert β j, parentOf := s.parentOf.insert β n.node }
        for β in n.children ++ n.dataChildren.filterMap id ++ n.caseChildren do
          modify fun s => { s with parentAll := s.parentAll.insert β n.node }
      -- 9b-2: the premise child of a ¬tgt(g) hypothesis resumes the node that applied the contradiction rule
      for n in sk do
        if C.forest.clauses[n.clause]!.resumes then
          let some π := n.children[0]? | continue
          let some β := n.intro | throwError "node {n.node} applies ¬tgt but has no introducing node"
          let some α := (← get).parentAll[β]? | throwError "the introducing node {β} of node {n.node} has no parent"
          modify fun s => { s with contraOf := s.contraOf.insert π α }
      for n in sk do
        let st ← get
        let me := if st.caseOfNode.contains n.node then (st.enterOf[n.node]?).getD n.node else n.node
        modify fun s => { s with enterOf := s.enterOf.insert n.node me }
        for β in n.children ++ n.dataChildren.filterMap id do
          let e := match st.contraOf[β]? with | some α => (st.enterOf[α]?).getD α | none => β
          modify fun s => { s with enterOf := s.enterOf.insert β e }
        for β in n.caseChildren do
          modify fun s => { s with enterOf := s.enterOf.insert β me }
      replay C sk 0 root.mvarId!
      groundOpen C E sk model
      instantiateMVars root
    let (t, _) ← go.run {}
    if t.hasMVar then
      throwError "metavariables remain in the decoded term {t}"
    Meta.check t
    return t
  catch ex =>
    if (← ex.toMessageData.toString).startsWith limitationPrefix then
      throwError "{ex.toMessageData}\nskeleton: {shown}"
    throwError "solve_by_sat: decoder failed on a satisfiable CNF (bug).\nskeleton: {shown}\nerror: {ex.toMessageData}"

end SolveBySat
