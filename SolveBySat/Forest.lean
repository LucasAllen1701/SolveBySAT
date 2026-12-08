/-
SolveBySat.Forest: clauses, goal positions, frames, and the well-formedness check
(SPEC §4.2, §4.3). Port of `Goal`, `Clause` and `Problem` in `reference/enc.py`.

Forests are written as trees (`GoalT`, `ClauseT`) and flattened into a `Forest`, whose
goal positions and clauses are numbered in the prototype's order: the root goal gets id 0,
then pre-order through local hypotheses and premises, then the global clauses.
Pure: no `Lean.Meta`.
-/
import SolveBySat.Term

namespace SolveBySat

mutual
/-- A goal formula: eigenvariables `eig`, local hypotheses `hyps`, target `tgt`. -/
inductive GoalT where
  | mk (tgt : Term) (eig : List String) (hyps : List ClauseT)
/-- A clause formula: clause variables `vars`, premises `prems`, head `head`. -/
inductive ClauseT where
  | mk (name : String) (head : Term) (vars : List String) (prems : List GoalT)
end

instance : Inhabited GoalT := ⟨.mk default [] []⟩
instance : Inhabited ClauseT := ⟨.mk default default [] []⟩

/-- Goal position `g` (SPEC §4.2). -/
structure GoalPos where
  tgt : Term
  eig : Array String
  /-- Ids of the clauses made from this goal's Prop binders. -/
  hyps : Array Nat
  /-- `Env(g)`, sorted. -/
  env : Array String
  /-- Type templates of the non-ground rigid positions of `tgt`, by template path. `none`
  means unknown (untyped forests, or a type that could not be compiled). -/
  tgtTypes : Array (Array Nat × Option Term) := #[]
  /-- For a data position (SPEC §6.9): the clause variable whose value a child builds. The
  position has no binders and its target is the variable's type. -/
  dataVar : Option String := none
  /-- 9c (M9_PLAN 6.8): the index of each eigenvariable among the position's own binders (data and Prop,
  in order). Empty: `eig[i]` is binder `i` (the eigenvariables come first). -/
  eigPos : Array Nat := #[]
  deriving Inhabited, Repr

/-- 9b (M9_PLAN 5.1): the kind of an elimination clause. -/
inductive ElimKind where
  | or | ex | falso
  /-- 9c (M9_PLAN 6.8, 6.9): a case analysis or structural induction on a data binder (`Clause.induct`). -/
  | induct
  deriving BEq, Hashable, Repr, Inhabited

def ElimKind.name : ElimKind → String
  | .or => "Or.elim" | .ex => "Exists.elim" | .falso => "False.elim" | .induct => "induct"

/-- 9c (M9_PLAN 6.8): a case of a case analysis or induction on binder `binder` of goal position `goal`. Its
case child re-enters `goal`: the binders before `binder` keep the parent's values, `binder` is `term` over the
case position's eigenvariables (the constructor's fields) and the variables of `renv`, and the binders after it
are introduced again. `renv` is `Env(goal)` and the position's own eigenvariables before `binder`: with the
fields, the Env of the induction hypotheses. `termTypes` are the type templates of `term`'s non-ground positions,
by path from `term` (`#[]` is the term). -/
structure ReEntry where
  goal : Nat
  binder : String
  term : Term
  renv : Array String := #[]
  termTypes : Array (Array Nat × Option Term) := #[]
  deriving Inhabited, Repr

/-- 9b (M9_PLAN 5.1, amendment 6.5): a case position, case `idx` of elimination clause `elim`. No node
solves it; a node is its case child (literal `zc` in the encoder) and resumes its parent's goal position.
Its static variables are the fresh copies of the elimination clause's frame (fix 1: `(copy, original)`,
a root eigenvariable as `(v, v)`) and, for `Exists.elim`, the eigenvariable `eig`. Its case hypotheses
are the clauses with `caseOf` this position. -/
structure CasePos where
  elim : Nat
  idx : Nat
  frame : Array (String × String) := #[]
  eig : Array String := #[]
  hyps : Array Nat := #[]
  /-- 9c: a case of an induction clause (a re-entry position). -/
  reentry : Option ReEntry := none
  deriving Inhabited, Repr

/-- The Env of a case position's hypotheses: its copies and its eigenvariable, sorted (9c: for a re-entry
position, `renv` and the fields). -/
def CasePos.env (cp : CasePos) : Array String :=
  (cp.frame.map (·.1) ++ (cp.reentry.map (·.renv)).getD #[] ++ cp.eig).qsort (· < ·)

/-- Clause `c` (SPEC §4.2). -/
structure Clause where
  name : String
  head : Term
  vars : Array String
  /-- Goal position id of each premise. -/
  prems : Array Nat
  /-- `Env(c)`, sorted. -/
  env : Array String
  /-- `some g` if the clause is local to goal position `g`; `none` for a global clause. -/
  localOf : Option Nat
  /-- Type templates of the non-ground rigid positions of `head`, by template path. -/
  headTypes : Array (Array Nat × Option Term) := #[]
  /-- A built-in connective rule of goal position `localOf` (SPEC §4.2): applicable only
  at the node that owns that goal position (`cl(β, c) ⇒ u(β, β)`, §6.3). -/
  builtin : Bool := false
  /-- Data positions (SPEC §6.9): for some clause variables, an optional child that builds
  the variable's value. Child indices follow the premises. -/
  dataPos : Array (String × Nat) := #[]
  /-- For a data clause (SPEC §6.9): the value template, the constant or eigenvariable
  applied to the clause's variables. Its head is the result type. -/
  dataVal : Option Term := none
  /-- Type templates of the value's positions, by path from the value (`#[]` = the value). -/
  valueTypes : Array (Array Nat × Option Term) := #[]
  /-- 9b: an elimination clause (no head: it applies at every proposition position, M9_PLAN 5.1). -/
  elim : Option ElimKind := none
  /-- 9b: its case positions, in order; their child indices follow the premises and data positions. -/
  cases : Array Nat := #[]
  /-- 9b: a clause local to a case position (a case hypothesis, or an elimination clause made from one). -/
  caseOf : Option Nat := none
  /-- 9c: an induction clause (`elim = some .induct`) on the candidate `(g, b)`: it matches only `g`. -/
  induct : Option (Nat × String) := none
  /-- 9c: for a clause local to a goal position made from its own binder `i` (a Prop binder's paths, or an
  eigenvariable's data clause), `i`. A re-entry child at a binder before `i` introduces it again. -/
  hypPos : Option Nat := none
  /-- 9b-2 (M9_PLAN 6.12, fix B of 6.13): the contradiction rule of goal position `g` (`Classical.byContradiction`),
  a built-in clause of `g` with head `tgt(g)` and one premise, the position `F_g` (target `False`, one Prop binder
  `¬tgt(g)`). -/
  contra : Option Nat := none
  /-- 9b-2: the hypothesis `¬tgt(g)` of `F_g`: its one premise is `g` itself, which its premise child resumes at
  the node that applied the contradiction rule (literal `rp` in the encoder). -/
  resumes : Bool := false
  deriving Inhabited, Repr

/-- Neither local to a goal position nor to a case position. -/
def Clause.isGlobal (c : Clause) : Bool := c.localOf.isNone && c.caseOf.isNone

structure Forest where
  goals : Array GoalPos := #[]
  clauses : Array Clause := #[]
  /-- Type template of each static variable (term kind). Missing or `none`: unknown. -/
  varTypes : Array (String × Option Term) := #[]
  /-- Type template of each ground term that occurs in a template. -/
  groundTypes : Array (Term × Option Term) := #[]
  /-- Static variables of kind `level` (universe parameters of constants in `H`, SPEC
  §4.3); all others are of kind `term`. -/
  levelVars : Array String := #[]
  /-- 9b: the case positions (M9_PLAN 5.1). Empty without `cases`. -/
  cases : Array CasePos := #[]
  deriving Inhabited, Repr

namespace Forest

def sortStrs (xs : Array String) : Array String := xs.qsort (· < ·)

/-- The goal frame of `g`: `Env(g) ∪ eig(g)`. -/
def goalFrame (F : Forest) (g : Nat) : Array String :=
  sortStrs (F.goals[g]!.env ++ F.goals[g]!.eig)

/-- The clause frame of `c`: `Env(c) ∪ vars(c)`, sorted. -/
def clauseFrame (F : Forest) (c : Nat) : Array String :=
  sortStrs (F.clauses[c]!.env ++ F.clauses[c]!.vars)

/-- Largest number of children of any clause (`A`): premises and data positions. -/
def maxPrems (F : Forest) : Nat :=
  F.clauses.foldl (fun m c => max m (c.prems.size + c.dataPos.size + c.cases.size)) 0

/-- 9b: the child index of case `i` of clause `c`. -/
def caseIndex (F : Forest) (c i : Nat) : Nat :=
  F.clauses[c]!.prems.size + F.clauses[c]!.dataPos.size + i

/-- 9b: the eigenvariables of case positions `(j, x)`, in case order. -/
def caseEigs (F : Forest) : Array (Nat × String) := Id.run do
  let mut out := #[]
  for j in [0:F.cases.size] do
    for b in F.cases[j]!.eig do out := out.push (j, b)
  return out

/-- 9c: the index of eigenvariable `b` of goal position `g` among its own binders. -/
def eigIndex (F : Forest) (g : Nat) (b : String) : Nat :=
  let gp := F.goals[g]!
  let i := (gp.eig.idxOf? b).getD 0
  gp.eigPos[i]?.getD i

/-- 9c: the re-entry positions `(j, g, b)`, in case order. -/
def reentries (F : Forest) : Array (Nat × Nat × String) := Id.run do
  let mut out := #[]
  for j in [0:F.cases.size] do
    if let some r := F.cases[j]!.reentry then out := out.push (j, r.goal, r.binder)
  return out

/-- All eigenvariable binders `(g, b)`, in goal order (SPEC §5.3, `E`). -/
def eigs (F : Forest) : Array (Nat × String) := Id.run do
  let mut out := #[]
  for g in [0:F.goals.size] do
    for b in F.goals[g]!.eig do out := out.push (g, b)
  return out

private abbrev FM := StateT Forest (Except String)

private def checkScope (what : String) (t : Term) (scope : Array String) : FM Unit := do
  for v in t.varsOf do
    unless scope.contains v do
      throw s!"{what} {t} mentions variable {v}, which is not in scope"

mutual
private partial def addGoal (g : GoalT) (env : Array String) : FM Nat := do
  let .mk tgt eig hyps := g
  let id := (← get).goals.size
  let env' := Forest.sortStrs env
  modify fun F => { F with goals := F.goals.push { tgt, eig := eig.toArray, hyps := #[], env := env' } }
  let scope := env ++ eig.toArray
  checkScope "target" tgt scope
  let mut hs := #[]
  for h in hyps do hs := hs.push (← addClause h scope (some id))
  modify fun F => { F with goals := F.goals.modify id fun gp => { gp with hyps := hs } }
  return id

private partial def addClause (c : ClauseT) (env : Array String) (loc : Option Nat) : FM Nat := do
  let .mk name head vars prems := c
  let id := (← get).clauses.size
  let cl : Clause := { name, head, vars := vars.toArray, prems := #[], env := Forest.sortStrs env, localOf := loc }
  modify fun F => { F with clauses := F.clauses.push cl }
  let scope := env ++ vars.toArray
  checkScope s!"head of {name}:" head scope
  let mut ps := #[]
  for p in prems do ps := ps.push (← addGoal p scope)
  modify fun F => { F with clauses := F.clauses.modify id fun cl => { cl with prems := ps } }
  return id
end

/-- Well-formedness (SPEC §4.3): every template is over its frame, every binder name is
unique, and no head or target is a bare variable. -/
def check (F : Forest) : Except String Unit := do
  for g in F.goals do
    for v in g.tgt.varsOf do
      unless g.env.contains v || g.eig.contains v do
        throw s!"target {g.tgt} mentions variable {v}, which is not in scope"
    if g.tgt.isVar then throw s!"target {g.tgt} is a bare variable"
  for c in F.clauses do
    for v in c.head.varsOf do
      unless c.env.contains v || c.vars.contains v do
        throw s!"head of {c.name}: {c.head} mentions variable {v}, which is not in scope"
    if c.head.isVar then throw s!"head of {c.name} is a bare variable"
    if let some v := c.dataVal then
      for x in v.varsOf do
        unless c.env.contains x || c.vars.contains x do
          throw s!"value of {c.name}: {v} mentions variable {x}, which is not in scope"
    for (b, g) in c.dataPos do
      unless c.vars.contains b do throw s!"data position of {c.name} for {b}, which is not its variable"
      unless F.goals[g]!.dataVar == some b do throw s!"goal position {g} is not the data position of {b}"
  for h : j in [0:F.cases.size] do
    let cp := F.cases[j]
    let e := F.clauses[cp.elim]!
    unless e.cases[cp.idx]? == some j do throw s!"case position {j} is not case {cp.idx} of clause {cp.elim}"
    for (_, v) in cp.frame do
      unless e.env.contains v || e.vars.contains v do throw s!"case position {j} copies {v}, not in its clause's frame"
    if let some r := cp.reentry then
      unless e.induct == some (r.goal, r.binder) do throw s!"case position {j} re-enters a goal its clause does not eliminate"
      unless F.goals[r.goal]!.eig.contains r.binder do throw s!"case position {j}: {r.binder} is not an eigenvariable of its goal"
      for v in r.term.varsOf do
        unless r.renv.contains v || cp.eig.contains v do throw s!"case position {j}: its term mentions {v}, not in scope"
    for c in cp.hyps do
      unless F.clauses[c]!.caseOf == some j do throw s!"case hypothesis {c} is not local to case position {j}"
  for c in F.clauses do
    if let some j := c.caseOf then
      unless c.env == F.cases[j]!.env do throw s!"clause {c.name}: its Env is not that of case position {j}"
  let binders := F.goals.flatMap (·.eig) ++ F.clauses.flatMap (·.vars) ++
    F.cases.flatMap (fun cp => cp.eig ++ (cp.frame.filter (fun (a, b) => a != b)).map (·.1))
  let mut seen : Std.HashSet String := {}
  for b in binders do
    if seen.contains b then throw s!"binder name {b} is not unique"
    seen := seen.insert b

/-- 9b-2: what a node resuming goal position `g` reads (9b's resume links): `below(g)`, `eig(g)` and the variables
below g's re-entry positions. -/
def resumeReads (F : Forest) (gs js : Array (Std.HashSet String)) (g : Nat) : Std.HashSet String := Id.run do
  let mut v := gs[g]!.insertMany F.goals[g]!.eig
  for h : j in [0:F.cases.size] do
    if let some r := F.cases[j].reentry then
      if r.goal == g then v := v.insertMany js[j]!
  return v

/-- 9b-2: the least fixpoint of `varsBelowAll`'s equations with the resume premises, from the values computed
without them (every set only grows). -/
partial def resumeFix (F : Forest) (gs0 cs0 js0 : Array (Std.HashSet String)) :
    Array (Std.HashSet String) × Array (Std.HashSet String) × Array (Std.HashSet String) := Id.run do
  let mut gs := gs0
  let mut cs := cs0
  let mut js := js0
  let mut locals : Array (Array Nat) := Array.replicate F.goals.size #[]
  let mut caseLocals : Array (Array Nat) := Array.replicate F.cases.size #[]
  for h : c in [0:F.clauses.size] do
    if let some g := F.clauses[c].localOf then locals := locals.modify g (·.push c)
    if let some j := F.clauses[c].caseOf then caseLocals := caseLocals.modify j (·.push c)
  let mut changed := true
  while changed do
    changed := false
    for h : c in [0:F.clauses.size] do
      let cl := F.clauses[c]
      let mut v := cs[c]!
      if cl.resumes then
        for g in cl.prems do v := v.insertMany (resumeReads F gs js g)
      else
        for g in cl.prems ++ cl.dataPos.map (·.2) do v := v.insertMany gs[g]!
      for j in cl.cases do
        for (c', o) in F.cases[j]!.frame do
          if js[j]!.contains c' then v := v.insert o
      if v.size != cs[c]!.size then cs := cs.set! c v; changed := true
    for h : g in [0:F.goals.size] do
      let mut v := gs[g]!
      for c in locals[g]! do v := v.insertMany cs[c]!
      if v.size != gs[g]!.size then gs := gs.set! g v; changed := true
    for h : j in [0:F.cases.size] do
      let mut v := js[j]!
      for c in caseLocals[j]! do v := v.insertMany cs[c]!
      if v.size != js[j]!.size then js := js.set! j v; changed := true
  return (gs, cs, js)

/-- For frame pruning (SPEC §6.10, milestone 6 requirement 2): the static variables that
occur anywhere below each goal position and each clause. Below a goal position: its
target, the types of its eigenvariables and of its target positions, its data variable
(a data position "uses" the variable it builds), and everything below its local clauses
(hypotheses, built-in rules, eigenvariable data clauses). Below a clause: its head, its
value, the types of its variables and of its head and value positions, and everything
below its premises and data positions. The forest is a tree, so each set is computed
once.

9b: with the case positions: below a case position, its eigenvariable and its type and
everything below its local clauses; below an elimination clause, also every original `v` of a copy `v′`
that is below one of its case positions (the case link reads `v` at the clause, fix 1 of amendment 6.5). -/
partial def varsBelowAll (F : Forest) :
    Array (Std.HashSet String) × Array (Std.HashSet String) × Array (Std.HashSet String) := Id.run do
  let types : Std.HashMap String (Option Term) := F.varTypes.foldl (fun m (b, t) => m.insert b t) {}
  let tyVars := fun (t? : Option Term) => match t? with | some t => t.varsOf | none => {}
  let mut locals : Array (Array Nat) := Array.replicate F.goals.size #[]
  let mut caseLocals : Array (Array Nat) := Array.replicate F.cases.size #[]
  for h : c in [0:F.clauses.size] do
    if let some g := F.clauses[c].localOf then locals := locals.modify g (·.push c)
    if let some j := F.clauses[c].caseOf then caseLocals := caseLocals.modify j (·.push c)
  let mut gs : Array (Option (Std.HashSet String)) := Array.replicate F.goals.size none
  let mut cs : Array (Option (Std.HashSet String)) := Array.replicate F.clauses.size none
  let mut js : Array (Option (Std.HashSet String)) := Array.replicate F.cases.size none
  -- a goal or clause is computed once all its children are (repeat until all are)
  let order : Array (Nat × Nat) :=
    ((Array.range F.goals.size).map (0, ·) ++ (Array.range F.clauses.size).map (1, ·) ++
     (Array.range F.cases.size).map (2, ·))
  let mut done := false
  while !done do
    done := true
    for (kind, i) in order do
      if kind == 2 then
        if js[i]!.isSome then continue
        let kids := caseLocals[i]!
        if kids.any (cs[·]!.isNone) then done := false; continue
        let cp := F.cases[i]!
        let mut v : Std.HashSet String := {}
        for b in cp.eig do
          v := v.insert b
          v := v.insertMany (tyVars ((types.get? b).getD none))
        -- 9c: a re-entry position reads its binder, its term and the term's types
        if let some r := cp.reentry then
          v := v.insert r.binder
          v := v.insertMany r.term.varsOf
          for (_, t) in r.termTypes do v := v.insertMany (tyVars t)
        for c in kids do v := v.insertMany cs[c]!.get!
        js := js.set! i (some v)
      else if kind == 0 then
        if gs[i]!.isSome then continue
        let gp := F.goals[i]!
        let kids := locals[i]!
        if kids.any (cs[·]!.isNone) then done := false; continue
        let mut v := gp.tgt.varsOf
        if let some b := gp.dataVar then v := v.insert b
        for b in gp.eig do v := v.insertMany (tyVars ((types.get? b).getD none))
        for (_, t) in gp.tgtTypes do v := v.insertMany (tyVars t)
        for c in kids do v := v.insertMany cs[c]!.get!
        gs := gs.set! i (some v)
      else
        if cs[i]!.isSome then continue
        let cl := F.clauses[i]!
        -- 9b-2: the resumed premise of `¬tgt(g)` is not a child here (it is `g`, an ancestor); see `resumeBelow`
        let kids := (if cl.resumes then #[] else cl.prems) ++ cl.dataPos.map (·.2)
        if kids.any (gs[·]!.isNone) then done := false; continue
        if cl.cases.any (js[·]!.isNone) then done := false; continue
        let mut v := cl.head.varsOf
        if let some val := cl.dataVal then v := v.insertMany val.varsOf
        for b in cl.vars do v := v.insertMany (tyVars ((types.get? b).getD none))
        for (_, t) in cl.headTypes do v := v.insertMany (tyVars t)
        for (_, t) in cl.valueTypes do v := v.insertMany (tyVars t)
        for g in kids do v := v.insertMany gs[g]!.get!
        for j in cl.cases do
          let bj := js[j]!.get!
          for (c', o) in F.cases[j]!.frame do
            if bj.contains c' then v := v.insert o
        cs := cs.set! i (some v)
  let gs0 := gs.map (·.getD {})
  let cs0 := cs.map (·.getD {})
  let js0 := js.map (·.getD {})
  if !F.clauses.any (·.resumes) then return (gs0, cs0, js0)
  -- 9b-2 (M9_PLAN 6.12): the resume premise of `¬tgt(g)` reads what a resuming node of g reads: below(g), eig(g),
  -- and what g's re-entry positions read (9b's resume links). The forest now has cycles g → k_g → F_g → ¬tgt(g)
  -- → g, so the sets are the least fixpoint, by iteration from the tree's values.
  resumeFix F gs0 cs0 js0

/-- `varsBelowAll` without the case positions. -/
partial def varsBelow (F : Forest) : Array (Std.HashSet String) × Array (Std.HashSet String) :=
  let (gs, cs, _) := F.varsBelowAll
  (gs, cs)

/-- Flatten and check a forest: every template is over its frame, every binder name is
unique, and no head or target is a bare variable. -/
def build (goal : GoalT) (globals : List ClauseT) : Except String Forest := do
  let go : FM Unit := do
    discard <| addGoal goal #[]
    for c in globals do discard <| addClause c #[] none
  let ((), F) ← go.run {}
  F.check
  return F

/-- Milestone 9a-2: append clauses to a flattened forest, each global (`none`) or local to a goal
position, with its premises as new goal positions, and check the result. Used for the equality
rules of `SolveBySat.Rules` in the differential tests; the compiler builds the same clauses by
compiling their statements. -/
def extend (F : Forest) (cs : Array (ClauseT × Option Nat)) : Except String Forest := do
  let go : FM Unit := do
    for (c, loc) in cs do
      let F ← get
      let env := match loc with
        | some g => F.goals[g]!.env ++ F.goals[g]!.eig
        | none => #[]
      let id ← addClause c env loc
      -- a local clause is introduced at its goal position (the reference prover reads `hyps`)
      if let some g := loc then
        modify fun F => { F with goals := F.goals.modify g fun gp => { gp with hyps := gp.hyps.push id } }
  let ((), F') ← go.run F
  F'.check
  return F'

end Forest
/-! ## Equality rules (milestone 9a-2, M9_PLAN 3 and amendment 6.1): selection and clause shapes

Pure: the compiler (`SolveBySat.Compile`) runs this selection on the forest it compiled, builds each
selected rule's statement and proof in `MetaM`, compiles the statement as a clause, and checks that
the clause equals the one `mkRule` / `mkCore` build here (up to the names of its variables). The
differential tests (`Test/M9Diff.lean`) add the clauses `mkRule` / `mkCore` build to random forests.

- A *term position* of a rigid node is a template argument at which a rule may rewrite: the
  compiler marks them from the symbol's type (8a's eligibility, M8_PLAN amendment 4.1 decision 3).
  Every other argument (universe levels, types, instances, proofs, the head of an `app` node,
  arguments the result type depends on) is the node's *context*.
- A rule is made per (kind, symbol, position, context) (M9_DESIGN 6.4). Its *row* is that of its
  context's variables: none (`ground`), the root's eigenvariables only (`root`: the clause is local to
  the root), or the variables of one clause of H only (`hvars`: the rule is polymorphic in fresh
  copies of them). A context with any other variable fits no row and gives no rule.
- *Strict selection* (M9_DESIGN 6.5). The sources are the clauses whose head is an `Eq` atom (H,
  local hypotheses, `propext` paths). The source symbols are the symbols of their rigid sides; an
  eigenvariable is rigid (it is fixed in the proof), a clause variable is not. The
  terms of interest are the target atoms (from the atom itself) and the sources' sides; on each, the
  path from its root down to each rigid occurrence of a source symbol is a spine, and every node on
  it gets a rule at the position that leads down the spine: substitution at a target atom,
  congruence below. A spine that passes a non-term position gives no rules.
- The *liberal variant* gives every term position of every node of every atom (targets and heads) a
  rule; it is counted, not built (owner decision 2), except by the selection mutation of 3.2 and, from
  9a-4, the user option `rewriteLiberal` (M9_PLAN 6.3).
- The *equality core* (6.1, clarification 1): `Eq.refl`, `Eq.symm` and `Eq.trans` per (level, type)
  at which an `Eq` atom occurs after the rules are made: in a target, in a source's head, or in a
  congruence rule's head.
-/

namespace Rules

open Std

inductive Kind where
  | subst | congr | refl | symm | trans
  deriving BEq, Hashable, Repr, Inhabited, Ord

def Kind.name : Kind → String
  | .subst => "subst" | .congr => "congr" | .refl => "refl" | .symm => "symm" | .trans => "trans"

def Kind.isCore : Kind → Bool
  | .refl | .symm | .trans => true
  | _ => false

inductive Row where
  | ground | root | hvars
  deriving BEq, Hashable, Repr, Inhabited, Ord

def Row.name : Row → String
  | .ground => "ground" | .root => "root" | .hvars => "H"

/-- Where an atom is: the target of goal position `g`, or the head of clause `c`. -/
inductive Loc where
  | goal (g : Nat)
  | clause (c : Nat)
  deriving BEq, Hashable, Repr, Inhabited, Ord

/-- The term positions of a symbol (by template argument), and the number of leading template
arguments that are not positions in 8a's numbering (a constant's universe levels, an `app` node's
head), so that 8a's position is the template index minus `offset`. -/
structure Sig where
  mask : Array Bool
  offset : Nat
  /-- The positions that are not term positions but are positions of the symbol's type (testing
  only: the mutation check of M9_PLAN 3.2 makes rules at them, for the static motive check). -/
  mutantMask : Array Bool := #[]
  deriving Inhabited, Repr, BEq

abbrev Sigs := HashMap String Sig

/-- The key under which a node's signature is found: a constant by name and number of
arguments, an `app` node by its head variable and number of arguments. -/
def sigKey : Term → Option String
  | .app "app" as => match as[0]? with
    | some (Term.var v) => some s!"app:{v}/{as.size}"
    | _ => none
  | .app s as => if s.startsWith "c:" then some s!"{s}/{as.size}" else none
  | .var _ => none

/-- The symbol of a rigid node, for matching source symbols: an `app` node by its head variable;
binders, sorts, levels, bound variables and the proof placeholder have none. -/
def occSym : Term → Option String
  | .var _ => none
  | .app "app" as => match as[0]? with
    | some (Term.var v) => some s!"app:{v}"
    | _ => none
  | .app s _ =>
    if s == "lam" || s == "pi" || s == "sort" || s.startsWith Term.levelPrefix || s.startsWith "bvar:" ||
       s == Term.proofSym then none
    else some s

def subtermAt (t : Term) (path : Array Nat) : Option Term :=
  path.foldlM (fun u i => u.args[i]?) t

def atomAt (F : Forest) : Loc → Term
  | .goal g => F.goals[g]!.tgt
  | .clause c => F.clauses[c]!.head

def isEqAtom : Term → Bool
  | .app "c:Eq" as => as.size == 4
  | _ => false

def eqAtom (u τ a b : Term) : Term := .app "c:Eq" #[u, τ, a, b]

/-- A source (M9_PLAN 3.1): a clause that is not built in and not a data clause, whose head is an
`Eq` atom. -/
def isSource (F : Forest) (c : Nat) : Bool :=
  let cl := F.clauses[c]!
  !cl.builtin && cl.dataVal.isNone && isEqAtom cl.head

/-- An occurrence of a rule: the node at `path` in the atom at `loc`, rewritten at template
argument `pos`. For a core rule, the `Eq` atom at `loc` (path and pos are empty). -/
structure Occ where
  loc : Loc
  path : Array Nat := #[]
  pos : Nat := 0
  kind : Kind
  deriving BEq, Hashable, Repr, Inhabited

/-- The owner of each static variable: the goal position of an eigenvariable, the clause of a
clause variable. -/
def owners (F : Forest) : HashMap String Loc := Id.run do
  let mut m : HashMap String Loc := {}
  for h : g in [0:F.goals.size] do
    for b in F.goals[g].eig do m := m.insert b (.goal g)
  for h : c in [0:F.clauses.size] do
    for b in F.clauses[c].vars do m := m.insert b (.clause c)
  return m

partial def varsInOrder (ts : Array Term) : Array String :=
  ts.foldl go #[]
where
  go (acc : Array String) : Term → Array String
    | .var n => if acc.contains n then acc else acc.push n
    | .app _ as => as.foldl go acc

/-- The row of a context with variables `vs` (in a forest without rules). -/
def rowOf (F : Forest) (own : HashMap String Loc) (vs : Array String) : Option Row := do
  if vs.isEmpty then return .ground
  let os ← vs.mapM (own[·]?)
  if os.all (· == .goal 0) then return .root
  let .clause c := os[0]! | none
  unless os.all (· == .clause c) do none
  let cl := F.clauses[c]!
  unless cl.isGlobal && !cl.builtin do none
  return .hvars

/-- Rename the variables of an `hvars` context to `pre ++ "κi"`, in order of first occurrence. -/
def canonMap (row : Row) (ts : Array Term) (pre : String := "") : HashMap String String :=
  if row != .hvars then {} else
    (varsInOrder ts).foldl (init := {}) fun m v => m.insert v s!"{pre}κ{m.size}"

def rename (m : HashMap String String) (t : Term) : Term :=
  t.subst fun v => (m[v]?).map Term.var

def blankSym : String := "□"

/-- The node with its term positions blanked: its context. -/
def blank (node : Term) (sig : Sig) : Term :=
  match node with
  | .app s as => .app s (as.mapIdx fun j a => if sig.mask[j]?.getD false then .const blankSym else a)
  | t => t

/-- A rule's identity: kind, row, and its context in canonical form (`hvars` variables renamed),
with the position for substitution and congruence. -/
structure Key where
  kind : Kind
  row : Row
  tmpl : Array Term
  pos : Nat
  deriving BEq, Hashable, Repr, Inhabited

def Key.symbol (k : Key) : String := match k.tmpl[0]? with
  | some (Term.app "app" as) => match as[0]? with | some (Term.var v) => s!"app:{v}" | _ => "app"
  | some (Term.app s _) => s
  | _ => "?"

def occKey? (F : Forest) (own : HashMap String Loc) (sigs : Sigs) (o : Occ) : Option Key := do
  let atom := atomAt F o.loc
  if o.kind.isCore then
    let .app "c:Eq" as := atom | none
    let ctx := #[as[0]!, as[1]!]
    let row ← rowOf F own (varsInOrder ctx)
    let m := canonMap row ctx
    return { kind := o.kind, row, tmpl := ctx.map (rename m), pos := 0 }
  let node ← subtermAt atom o.path
  let sig ← sigs[← sigKey node]?
  let b := blank node sig
  let row ← rowOf F own (varsInOrder #[b])
  let m := canonMap row #[b]
  return { kind := o.kind, row, tmpl := #[rename m b], pos := o.pos }

structure Selection where
  /-- The rules made (strict, or liberal for the selection mutation), deduplicated by key, in
  order of first occurrence: targets in goal order, then sources' sides, each in pre-order. -/
  rules : Array (Key × Occ) := #[]
  /-- The rules the liberal variant would add to the strict ones (counted, not built). -/
  liberalExtra : Array Key := #[]
  /-- Source-symbol occurrences on a spine that passes a non-term position. -/
  broken : Nat := 0
  /-- Spine nodes whose context fits no row. -/
  noRow : Nat := 0
  /-- Every liberal candidate (for the context mutation of M9_PLAN 3.2). -/
  liberal : Array (Key × Occ) := #[]
  sources : Array Nat := #[]
  symbols : Array String := #[]
  deriving Inhabited

/-- The atoms of a forest that rules can rewrite: the targets of goal positions that are not data
positions, and the heads of clauses that are neither built in nor data clauses. -/
def atomLocs (F : Forest) : Array Loc := Id.run do
  let mut out := #[]
  for h : g in [0:F.goals.size] do
    if F.goals[g].dataVar.isNone then out := out.push (.goal g)
  for h : c in [0:F.clauses.size] do
    let cl := F.clauses[c]
    -- 9b: an elimination clause has no head atom
    if !cl.builtin && cl.dataVal.isNone && cl.elim.isNone then out := out.push (.clause c)
  return out

/-- Every node path below (and including) `root` in `t`, in pre-order. -/
partial def nodePaths (t : Term) (root : Array Nat) : Array (Array Nat) :=
  match subtermAt t root with
  | none => #[]
  | some u => go u root #[]
where
  go (u : Term) (p : Array Nat) (acc : Array (Array Nat)) : Array (Array Nat) :=
    let acc := acc.push p
    (Array.range u.args.size).foldl (fun acc i => go u.args[i]! (p.push i) acc) acc

/-- 9a-5 (M9_PLAN 6.7, M9_DESIGN 6.5): the three versions of the middle variant, narrowest first. -/
inductive Middle where
  | typed | untyped | reach
  deriving BEq, Hashable, Repr, Inhabited

def Middle.name : Middle → String
  | .typed => "typed" | .untyped => "untyped" | .reach => "reach"

def Middle.ofString? : String → Option Middle
  | "typed" => some .typed | "untyped" => some .untyped | "reach" => some .reach
  | _ => none

/-- The version `rewriteMiddle` uses when no other is given: `typed`, chosen in 9a-5 by M9_PLAN 6.7, step 3 (the
narrowest version for which the 5 goals qualify; all 5 qualify for `typed`, `eval/m9a5/selection/CHOICE.md`). -/
def Middle.chosen : Middle := .typed

/-- Is template argument `k` of `node` a term position (strict selection's test, with the ineligible
mutation's extra positions when `mutant`)? -/
def isTermPos (sigs : Sigs) (mutant : Bool) (node : Term) (k : Nat) : Bool :=
  match sigKey node >>= (sigs[·]?) with
  | some sig => sig.mask[k]?.getD false || (mutant && sig.mutantMask[k]?.getD false)
  | none => false

/-- The terms of interest (strict selection's): the target of every goal position that is not a data
position, then both sides of every source, as (location, root path). -/
def termRoots (F : Forest) (sources : Array Nat) : Array (Loc × Array Nat) := Id.run do
  let mut roots : Array (Loc × Array Nat) := #[]
  for h : g in [0:F.goals.size] do
    if F.goals[g].dataVar.isNone then roots := roots.push (.goal g, #[])
  for c in sources do
    roots := roots.push (.clause c, #[2])
    roots := roots.push (.clause c, #[3])
  return roots

/-- 9a-5: is `q` (below `root` in `atom`) reachable, every step from `root` down to it a term position? With
the spine's occurrences (substitution at the atom's root, congruence below). `noReach` (testing only) drops
the condition. -/
def spineTo (sigs : Sigs) (mutant noReach : Bool) (loc : Loc) (atom : Term) (root q : Array Nat) :
    Option (Array Occ) := Id.run do
  let mut occs := #[]
  for d in [root.size:q.size] do
    let p := q.extract 0 d
    let node := (subtermAt atom p).get!
    let k := q[d]!
    unless noReach || isTermPos sigs mutant node k do return none
    occs := occs.push { loc, path := p, pos := k, kind := if p.isEmpty then .subst else .congr : Occ }
  return some occs

/-- 9a-5: the open sides' sources: a source with a side that is a variable of its own clause. -/
def openSources (F : Forest) (own : HashMap String Loc) (sources : Array Nat) : Array Nat :=
  sources.filter fun c =>
    let as := F.clauses[c]!.head.args
    #[as[2]!, as[3]!].any fun t => match t with
      | .var v => own[v]? == some (.clause c)
      | _ => false

/-- 9a-5: the nodes whose type `typed` may need: the reachable nodes of the terms of interest (other than
their roots) that are clause-variable leaves, or all of them when some source has an open side. -/
def middleCandidates (F : Forest) (sigs : Sigs) (mutant : Bool := false) : Array (Loc × Array Nat) := Id.run do
  let own := owners F
  let sources := (Array.range F.clauses.size).filter (isSource F)
  let anyOpen := !(openSources F own sources).isEmpty
  let mut out := #[]
  for (loc, root) in termRoots F sources do
    let atom := atomAt F loc
    for q in nodePaths atom root do
      if q == root then continue
      let leaf := match subtermAt atom q with
        | some (.var v) => (own[v]? matches some (.clause _))
        | _ => false
      unless leaf || anyOpen do continue
      if (spineTo sigs mutant false loc atom root q).isSome then out := out.push (loc, q)
  return out

/-- 9a-5: do two type templates unify (clause variables renamed apart, eigenvariables rigid)? -/
def typesUnify (own : HashMap String Loc) (a b : Term) : Bool :=
  let rigid := fun (t : Term) => t.subst fun v =>
    if (own[v]? matches some (.goal _)) then some (.const s!"eig:{v}") else none
  Term.unifiableApart (rigid a) (rigid b)

/-- Strict selection (and the liberal count). `symbols` replaces the automatic choice of source
symbols (`rewriteSymbols`); `liberal` builds the liberal variant instead (the selection mutation).
`fixMutant` (testing only, 9a-5) reverts the fix to the liberal variant: candidates whose context has a
loose bound variable are made again. `middle` (9a-5) builds that version of the middle variant instead
(unless `liberal`), with the node types `nodeTypes` for `typed` (a node not in the map has an unknown type,
which unifies); `middleMutant` (testing only) removes or inverts one of its conditions: `noReach`,
`noStrict`, `noLeaf`, `noOpen`, `typeOff`, `typeInvert`. -/
def select (F : Forest) (sigs : Sigs) (symbols : Option (Array String) := none) (liberal : Bool := false)
    (mutant : Bool := false) (fixMutant : Bool := false) (middle : Option Middle := none)
    (nodeTypes : HashMap (Loc × Array Nat) Term := {}) (middleMutant : String := "") : Selection := Id.run do
  let own := owners F
  -- an eigenvariable is rigid: a side or an occurrence that is one has the symbol `eig:<name>`
  let sym? := fun (t : Term) => match t with
    | .var v => if (own[v]? matches some (.goal _)) then some s!"eig:{v}" else none
    | t => occSym t
  let sources := (Array.range F.clauses.size).filter (isSource F)
  let mut syms : Array String := #[]
  for c in sources do
    let as := F.clauses[c]!.head.args
    for side in #[as[2]!, as[3]!] do
      if let some s := sym? side then
        unless syms.contains s do syms := syms.push s
  if let some ss := symbols then syms := ss
  let isTerm := fun (node : Term) (k : Nat) =>
    match sigKey node >>= (sigs[·]?) with
    | some sig => sig.mask[k]?.getD false || (mutant && sig.mutantMask[k]?.getD false)
    | none => false
  -- the spines: (loc, root path, is a target atom)
  let mut roots : Array (Loc × Array Nat) := #[]
  for h : g in [0:F.goals.size] do
    if F.goals[g].dataVar.isNone then roots := roots.push (.goal g, #[])
  for c in sources do
    roots := roots.push (.clause c, #[2])
    roots := roots.push (.clause c, #[3])
  let mut seen : HashSet Key := {}
  let mut strict : Array (Key × Occ) := #[]
  let mut broken := 0
  let mut noRow := 0
  for (loc, root) in roots do
    let atom := atomAt F loc
    for q in nodePaths atom root do
      if q == root then continue
      let some s := subtermAt atom q >>= sym? | continue
      unless syms.contains s do continue
      -- the spine from the root down to q
      let mut ok := true
      let mut occs := #[]
      for d in [root.size:q.size] do
        let p := q.extract 0 d
        let node := (subtermAt atom p).get!
        let k := q[d]!
        unless isTerm node k do ok := false; break
        occs := occs.push { loc, path := p, pos := k, kind := if p.isEmpty then .subst else .congr : Occ }
      unless ok do broken := broken + 1; continue
      for o in occs do
        match occKey? F own sigs o with
        | none => noRow := noRow + 1
        | some key =>
          unless seen.contains key do
            seen := seen.insert key
            strict := strict.push (key, o)
  -- the liberal variant: every term position of every node of every atom
  let mut lib : Array (Key × Occ) := #[]
  let mut libSeen : HashSet Key := {}
  for loc in atomLocs F do
    let atom := atomAt F loc
    for p in nodePaths atom #[] do
      let node := (subtermAt atom p).get!
      -- 9a-5 (M9_PLAN 6.7, step 1): no rule at an occurrence whose context, the blanked node, has a bound
      -- variable whose binder is outside it (such a rule's clause cannot be built: the compiled statement
      -- abstracts the variable, the selection's clause keeps it loose)
      if !fixMutant && (match sigKey node >>= (sigs[·]?) with
          | some sig => (blank node sig).isOpen
          | none => false) then continue
      for k in [0:node.args.size] do
        unless isTerm node k do continue
        let o : Occ := { loc, path := p, pos := k, kind := if p.isEmpty then .subst else .congr }
        let some key := occKey? F own sigs o | continue
        unless libSeen.contains key do
          libSeen := libSeen.insert key
          lib := lib.push (key, o)
  let extra := (lib.filter fun (k, _) => !seen.contains k).map (·.1)
  -- 9a-5 (M9_DESIGN 6.5): the middle variant, the spines from each term of interest down to every endpoint
  let mut mid : Array (Key × Occ) := #[]
  if let some ver := middle then
    let mm := middleMutant
    let opens := openSources F own sources
    let srcTys : Array Term := sources.map fun c => F.clauses[c]!.head.args[1]!
    let openTys : Array Term := opens.map fun c => F.clauses[c]!.head.args[1]!
    let tyOk := fun (loc : Loc) (q : Array Nat) (tys : Array Term) =>
      if mm == "typeOff" then true else
      match nodeTypes[(loc, q)]? with
      | none => true
      | some ty => let r := tys.any (typesUnify own ty ·); if mm == "typeInvert" then !r else r
    let mut midSeen : HashSet Key := {}
    for (loc, root) in termRoots F sources do
      let atom := atomAt F loc
      for q in nodePaths atom root do
        if q == root then continue
        let some occs := spineTo sigs mutant (mm == "noReach") loc atom root q | continue
        let t := (subtermAt atom q).get!
        let strictE := mm != "noStrict" && (match sym? t with | some s => syms.contains s | none => false)
        let leaf := mm != "noLeaf" && (match t with | .var v => (own[v]? matches some (.clause _)) | _ => false)
        let openE := mm != "noOpen" && !opens.isEmpty
        let isEnd := match ver with
          | .reach => true
          | .untyped => strictE || leaf || openE
          | .typed => strictE || (leaf && tyOk loc q srcTys) || (openE && tyOk loc q openTys)
        unless isEnd do continue
        for o in occs do
          if let some key := occKey? F own sigs o then
            unless midSeen.contains key do
              midSeen := midSeen.insert key
              mid := mid.push (key, o)
  let chosen := if liberal then lib else if middle.isSome then mid else strict
  return { rules := chosen, liberalExtra := extra, broken, noRow, sources,
           symbols := syms, liberal := lib }

/-- The `Eq` atoms at which the equality core is made (6.1, clarification 1), in a forest with the
rules: every target, the head of every source, and the head of every congruence rule (`congr`, the
clause ids of the congruence rules). Deduplicated by key, in order of first occurrence. Kinds that H
already has (`skip`) are left out, and `trans` unless `eqTrans`. -/
def selectCore (F : Forest) (sources congr : Array Nat) (skip : Array Kind) (eqTrans : Bool) :
    Array (Key × Occ) := Id.run do
  let own := owners F
  let mut locs : Array Loc := #[]
  for h : g in [0:F.goals.size] do
    if F.goals[g].dataVar.isNone then locs := locs.push (.goal g)
  for c in sources ++ congr do locs := locs.push (.clause c)
  let kinds := #[Kind.refl, .symm] ++ (if eqTrans then #[Kind.trans] else #[])
  let kinds := kinds.filter (!skip.contains ·)
  let mut seen : HashSet Key := {}
  let mut out := #[]
  for loc in locs do
    unless isEqAtom (atomAt F loc) do continue
    for k in kinds do
      let o : Occ := { loc, kind := k }
      let some key := occKey? F own {} o | continue
      unless seen.contains key do
        seen := seen.insert key
        out := out.push (key, o)
  return out

/-- The types a substitution or congruence rule needs that the forest does not give: the level and
type of the rewritten position, and (congruence) of the node. -/
structure RuleTypes where
  posLvl : Term
  posTy : Term
  resLvl : Term := .const "lvl:zero"
  resTy : Term := .const "Prop"
  deriving Inhabited, Repr

/-- The 8a position of a key (template index minus the signature's offset). -/
def Key.pos8a (k : Key) (sigs : Sigs) : Nat :=
  match k.tmpl[0]? >>= sigKey >>= (sigs[·]?) with
  | some sig => k.pos - sig.offset
  | none => k.pos

/-- The clause of a substitution or congruence rule at occurrence `o`, its variables named with
the prefix `pre`, as a tree to append to the forest (global, or local to the root for the `root`
row). Variables: the context's (renamed, `hvars` only), then `a`, `b`, then one per other term
position. Congruence: `a = b → f(…a…) = f(…b…)`; substitution: `a = b → P(…b…) → P(…a…)`. -/
def mkRule (F : Forest) (sigs : Sigs) (key : Key) (o : Occ) (ty : RuleTypes) (name pre : String) :
    ClauseT × Option Nat :=
  let node := (subtermAt (atomAt F o.loc) o.path).get!
  let sig := sigs[(sigKey node).get!]!
  let m := canonMap key.row #[blank node sig, ty.posLvl, ty.posTy, ty.resLvl, ty.resTy] pre
  let ctxVars := (varsInOrder #[blank node sig, ty.posLvl, ty.posTy, ty.resLvl, ty.resTy]).filterMap (m[·]?)
  let a := s!"{pre}a"
  let b := s!"{pre}b"
  let xs := (Array.range node.args.size).filter fun j => j != key.pos && sig.mask[j]!
  let withArg (v : String) : Term := match node with
    | .app s as => .app s (as.mapIdx fun j t =>
        if j == key.pos then .var v else if sig.mask[j]! then .var s!"{pre}x{j}" else rename m t)
    | t => t
  let eqAB := eqAtom (rename m ty.posLvl) (rename m ty.posTy) (.var a) (.var b)
  let vars := (ctxVars ++ #[a, b] ++ xs.map (s!"{pre}x{·}")).toList
  let loc := if key.row == .root then some 0 else none
  let goal := fun (t : Term) => GoalT.mk t [] []
  match key.kind with
  | .congr =>
    (.mk name (eqAtom (rename m ty.resLvl) (rename m ty.resTy) (withArg a) (withArg b)) vars [goal eqAB], loc)
  | _ =>
    (.mk name (withArg a) vars [goal eqAB, goal (withArg b)], loc)

/-- The clause of a core rule at the (level, type) of `key`. -/
def mkCore (key : Key) (name pre : String) : ClauseT × Option Nat :=
  let m := canonMap key.row key.tmpl pre
  let ctxVars := (varsInOrder key.tmpl).filterMap (m[·]?)
  -- the key's tmpl is already canonical (κi); prefix them
  let u := rename m key.tmpl[0]!
  let τ := rename m key.tmpl[1]!
  let x := Term.var s!"{pre}x"
  let y := Term.var s!"{pre}y"
  let z := Term.var s!"{pre}z"
  let loc := if key.row == .root then some 0 else none
  let goal := fun (t : Term) => GoalT.mk t [] []
  let vs := ctxVars.toList
  match key.kind with
  | .refl => (.mk name (eqAtom u τ x x) (vs ++ [s!"{pre}x"]) [], loc)
  | .symm => (.mk name (eqAtom u τ y x) (vs ++ [s!"{pre}x", s!"{pre}y"]) [goal (eqAtom u τ x y)], loc)
  | _ => (.mk name (eqAtom u τ x z) (vs ++ [s!"{pre}x", s!"{pre}y", s!"{pre}z"])
            [goal (eqAtom u τ x y), goal (eqAtom u τ y z)], loc)

/-- The name of a rule clause: `rw.<symbol>.<kind>.<8a position>@<row>#<index>`, or
`rw.Eq.<kind>@<row>#<index>` for the core. -/
def ruleName (sigs : Sigs) (key : Key) (idx : Nat) : String :=
  let sym := (key.symbol.drop (if key.symbol.startsWith "c:" then 2 else 0)).toString
  if key.kind.isCore then s!"rw.Eq.{key.kind.name}@{key.row.name}#{idx}"
  else s!"rw.{sym}.{key.kind.name}.{key.pos8a sigs}@{key.row.name}#{idx}"

/-- Are two clause shapes equal up to a renaming of variables (a bijection, built as it goes)? -/
partial def alphaEq (ts us : Array Term) : Bool :=
  ts.size == us.size && ((ts.zip us).foldlM (fun m (t, u) => go t u m) (({} : HashMap String String), ({} : HashMap String String))).isSome
where
  go (t u : Term) (m : HashMap String String × HashMap String String) : Option (HashMap String String × HashMap String String) :=
    match t, u with
    | .var x, .var y =>
      match m.1[x]?, m.2[y]? with
      | some y', some x' => if y' == y && x' == x then some m else none
      | none, none => some (m.1.insert x y, m.2.insert y x)
      | _, _ => none
    | .app f as, .app g bs =>
      if f != g || as.size != bs.size then none
      else (as.zip bs).foldlM (fun m (a, b) => go a b m) m
    | _, _ => none

/-! ## 9a-4: trimming that keeps every proof (M9_PLAN 6.3)

A generated rule is left out when another clause B, kept, *covers* it: B's head and premises become the
rule's under one substitution σ of B's clause variables, up to the order of premises, with the conditions
of NOTES.md ("9a-4: the argument"). It is a *duplicate* when σ is a renaming of variables. Pure: the
compiler (`CompileOptions.rewriteTrim`) and the differential tests (`Test/M9Diff.lean`) use the same code. -/

inductive TrimReason where
  | duplicate | covered
  deriving BEq, Repr, Inhabited

def TrimReason.name : TrimReason → String
  | .duplicate => "duplicate" | .covered => "covered"

/-- A rule left out: its clause, the clause that covers it, the reason, and `perm` (premise `i` of the
coverer is premise `perm[i]` of the rule). -/
structure Trimmed where
  clause : Nat
  coverer : Nat
  reason : TrimReason
  perm : Array Nat
  deriving Inhabited, Repr

structure TrimResult where
  removed : Array Trimmed := #[]
  /-- Rules that some clause matches in shape (condition 1) but that are kept: the rule, the clause, and
  the first condition that fails. -/
  skipped : Array (Nat × Nat × String) := #[]
  deriving Inhabited

/-- Extend `σ` so that `σ(pat) = t`, where only the variables `pv` of `pat` may be substituted. -/
partial def matchInst (pv : HashSet String) (σ : HashMap String Term) : Term → Term → Option (HashMap String Term)
  | .var x, t =>
    if pv.contains x then
      match σ[x]? with
      | some u => if u == t then some σ else none
      | none => some (σ.insert x t)
    else if t == .var x then some σ else none
  | .app f as, .app g bs =>
    if f != g || as.size != bs.size then none
    else (as.zip bs).foldlM (fun σ (a, b) => matchInst pv σ a b) σ
  | _, _ => none

/-- The permutations of `[0, n)`, in lexicographic order. -/
partial def perms : List Nat → List (List Nat)
  | [] => [[]]
  | xs => xs.flatMap fun x => (perms (xs.erase x)).map (x :: ·)

partial def groundSubterms (acc : HashSet Term) (t : Term) : HashSet Term :=
  let acc := if t.isGround then acc.insert t else acc
  t.args.foldl groundSubterms acc

/-- Conditions 2 to 7 of the argument for a match `σ`, `perm` of rule `r` by clause `b` (condition 1 holds).
`none` if all hold, else the first that fails. -/
def trimCheck (F : Forest) (locals : Array (Array Nat)) (baseGround : HashSet Term)
    (varTy : HashMap String (Option Term)) (gTy : HashMap Term (Option Term))
    (r b : Nat) (σ : HashMap String Term) (perm : Array Nat) : Option String := Id.run do
  let R := F.clauses[r]!
  let B := F.clauses[b]!
  let isLvl := fun v => F.levelVars.contains v
  -- 7: availability
  if B.builtin || B.dataVal.isSome then return some "7: built-in or data clause"
  unless B.localOf.isNone || B.localOf == some 0 || B.localOf == R.localOf do
    return some "7: not available where the rule is"
  -- 9b: a case hypothesis is available only below its case child; an elimination clause has no head
  if B.caseOf.isSome || B.elim.isSome then return some "7: not available where the rule is"
  -- 6: plain premises, no data positions
  unless R.dataPos.isEmpty && B.dataPos.isEmpty do return some "6: data positions"
  for g in R.prems ++ B.prems do
    let gp := F.goals[g]!
    unless gp.eig.isEmpty && gp.hyps.isEmpty && locals[g]!.isEmpty do
      return some "6: a premise with binders or local clauses"
  -- 2: every variable of B occurs in its head or a premise target
  let occ := B.prems.foldl (fun s g => s.insertMany F.goals[g]!.tgt.varsOf) B.head.varsOf
  for x in B.vars do
    unless occ.contains x do return some "2: a variable not in the head or premises"
  -- 3, 4, 5 (variables)
  let rFrame := R.env ++ R.vars
  for x in B.vars do
    let some s := σ[x]? | return some "2: a variable not in the head or premises"
    match s with
    | .var y =>
      unless rFrame.contains y do return some "3: not a variable of the rule's frame"
      if isLvl x != isLvl y then return some "3: kind"
      if !isLvl x then
        if let some tb := (varTy[x]?).getD none then
          match (varTy[y]?).getD none with
          | some ty => if tb.subst (σ[·]?) != ty then return some "5: variable types differ"
          | none => return some "5: the rule's variable type is unknown"
    | t =>
      unless t.isGround do return some "3: a non-ground compound value"
      if isLvl x then
        unless t.isLevel do return some "3: kind"
      else
        unless t.isTermKind do return some "3: kind (level, proof or open)"
        if let some tb := (varTy[x]?).getD none then
          match (gTy[t]?).getD none with
          | some tg => if tg.isGround && tb.subst (σ[·]?) != tg then return some "5: ground value's type differs"
          | none => pure ()
      unless baseGround.contains t do return some "4: a ground value only in rules"
  -- 5 (positions): B's known position types are σ of R's
  let posOk := fun (bt rt : Array (Array Nat × Option Term)) => bt.all fun (p, tb?) =>
    match tb? with
    | none => true
    | some tb => match rt.find? (·.1 == p) with
      | some (_, some tr) => tb.subst (σ[·]?) == tr
      | some (_, none) => false
      -- B's position is ground in R (σ of a ground context): not an object of R
      | none => ((subtermAt R.head p).map (·.isGround)).getD false
  unless posOk B.headTypes R.headTypes do return some "5: head position types"
  for i in [0:B.prems.size] do
    let gb := F.goals[B.prems[i]!]!
    let gr := F.goals[R.prems[perm[i]!]!]!
    let ok := gb.tgtTypes.all fun (p, tb?) =>
      match tb? with
      | none => true
      | some tb => match gr.tgtTypes.find? (·.1 == p) with
        | some (_, some tr) => tb.subst (σ[·]?) == tr
        | some (_, none) => false
        | none => ((subtermAt gr.tgt p).map (·.isGround)).getD false
    unless ok do return some "5: premise position types"
  return none

/-- Does `b` cover rule `r` (condition 1 and the others)? The first premise order that passes, with the
reason, or the first failing condition of a shape match. -/
def covers (F : Forest) (locals : Array (Array Nat)) (baseGround : HashSet Term)
    (varTy : HashMap String (Option Term)) (gTy : HashMap Term (Option Term)) (r b : Nat) :
    Option (Except String (TrimReason × Array Nat)) := Id.run do
  let R := F.clauses[r]!
  let B := F.clauses[b]!
  if R.prems.size != B.prems.size || R.prems.size > 6 then return none
  let pv : HashSet String := B.vars.foldl (·.insert ·) {}
  let some σ0 := matchInst pv {} B.head R.head | return none
  let mut fail : Option String := none
  for p in perms (List.range B.prems.size) do
    let perm := p.toArray
    let σ? := (Array.range B.prems.size).foldlM (init := σ0) fun σ i =>
      matchInst pv σ F.goals[B.prems[i]!]!.tgt F.goals[R.prems[perm[i]!]!]!.tgt
    let some σ := σ? | continue
    match trimCheck F locals baseGround varTy gTy r b σ perm with
    | some e => if fail.isNone then fail := some e
    | none =>
      -- a duplicate: σ a bijective renaming of B's variables onto R's
      let img := B.vars.filterMap fun x => match σ[x]? with | some (Term.var y) => some y | _ => none
      let dup := img.size == B.vars.size && B.vars.size == R.vars.size &&
        img.all R.vars.contains && (img.foldl (·.insert ·) ({} : HashSet String)).size == img.size
      return some (.ok (if dup then .duplicate else .covered, perm))
  return fail.map .error

/-- The trimming of M9_PLAN 6.3: `isRule c` marks the generated rules (only those are removed). The rules
are taken in clause order; each is removed in favour of the first duplicate, else the first covering
clause, among the non-rules then the rules (clause order, removed ones skipped), and that clause is pinned. -/
structure TrimCtx where
  locals : Array (Array Nat)
  baseGround : HashSet Term
  varTy : HashMap String (Option Term)
  gTy : HashMap Term (Option Term)

def TrimCtx.of (F : Forest) (isRule : Nat → Bool) : TrimCtx := Id.run do
  let C := F.clauses.size
  let mut locals : Array (Array Nat) := Array.replicate F.goals.size #[]
  for h : c in [0:C] do
    if let some g := F.clauses[c].localOf then locals := locals.modify g (·.push c)
  -- the ground terms of atoms outside the rules (targets of goal positions that are not a rule's premise)
  let mut ruleGoal : HashSet Nat := {}
  for h : c in [0:C] do
    if isRule c then for g in F.clauses[c].prems ++ F.clauses[c].dataPos.map (·.2) do ruleGoal := ruleGoal.insert g
  let mut baseGround : HashSet Term := {}
  for h : g in [0:F.goals.size] do
    unless ruleGoal.contains g do baseGround := groundSubterms baseGround F.goals[g].tgt
  for h : c in [0:C] do
    unless isRule c do
      baseGround := groundSubterms baseGround F.clauses[c].head
      if let some v := F.clauses[c].dataVal then baseGround := groundSubterms baseGround v
  return { locals, baseGround, varTy := F.varTypes.foldl (fun m (v, t) => m.insert v t) {},
           gTy := F.groundTypes.foldl (fun m (g, t) => m.insert g t) {} }

/-- Is rule `r` a duplicate of, or covered by, any other clause (removed or not)? For the mutation check of
M9_PLAN 6.3: a rule for which this is false is one that trimming must never leave out. -/
def coveredAtAll (F : Forest) (isRule : Nat → Bool) (r : Nat) : Bool :=
  let X := TrimCtx.of F isRule
  (Array.range F.clauses.size).any fun b => b != r &&
    (covers F X.locals X.baseGround X.varTy X.gTy r b matches some (.ok _))

def trim (F : Forest) (isRule : Nat → Bool) : TrimResult := Id.run do
  let C := F.clauses.size
  let X := TrimCtx.of F isRule
  let (locals, baseGround, varTy, gTy) := (X.locals, X.baseGround, X.varTy, X.gTy)
  let order := (Array.range C).filter (!isRule ·) ++ (Array.range C).filter isRule
  let mut removed : HashSet Nat := {}
  let mut pinned : HashSet Nat := {}
  let mut out : TrimResult := {}
  for r in [0:C] do
    unless isRule r do continue
    if pinned.contains r then continue
    let mut found : Option Trimmed := none
    let mut firstCov : Option Trimmed := none
    let mut firstFail : Option (Nat × String) := none
    for b in order do
      if b == r || removed.contains b then continue
      match covers F locals baseGround varTy gTy r b with
      | none => pure ()
      | some (.error e) => if firstFail.isNone then firstFail := some (b, e)
      | some (.ok (.duplicate, perm)) =>
        found := some { clause := r, coverer := b, reason := .duplicate, perm }
        break
      | some (.ok (.covered, perm)) =>
        if firstCov.isNone then firstCov := some { clause := r, coverer := b, reason := .covered, perm }
    match found <|> firstCov with
    | some t =>
      removed := removed.insert r
      pinned := pinned.insert t.coverer
      out := { out with removed := out.removed.push t }
    | none =>
      if let some (b, e) := firstFail then out := { out with skipped := out.skipped.push (r, b, e) }
  return out

end Rules

namespace Forest

/-- 9a-4: the forest without the clauses `drop`, their premise and data positions, and (recursively)
the clauses local to those positions; clause and goal ids renumbered in order. Also returns the new id
of each old clause and goal (`none`: removed). The variable types, level variables and ground terms
recorded only for what is removed are dropped. With `drop` empty, `F` itself. -/
partial def dropClauses (F : Forest) (drop : Array Nat) : Forest × Array (Option Nat) × Array (Option Nat) := Id.run do
  let C := F.clauses.size
  let G := F.goals.size
  if drop.isEmpty then
    return (F, (Array.range C).map some, (Array.range G).map some)
  let mut locals : Array (Array Nat) := Array.replicate G #[]
  for h : c in [0:C] do
    if let some g := F.clauses[c].localOf then locals := locals.modify g (·.push c)
  let mut dc : Array Bool := Array.replicate C false
  let mut dg : Array Bool := Array.replicate G false
  let mut todo : Array Nat := drop
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if dc[c]! then continue
    dc := dc.set! c true
    for g in F.clauses[c]!.prems ++ F.clauses[c]!.dataPos.map (·.2) do
      dg := dg.set! g true
      todo := todo ++ locals[g]!
  let mut cmap : Array (Option Nat) := #[]
  let mut k := 0
  for c in [0:C] do
    if dc[c]! then cmap := cmap.push none else cmap := cmap.push (some k); k := k + 1
  let mut gmap : Array (Option Nat) := #[]
  k := 0
  for g in [0:G] do
    if dg[g]! then gmap := gmap.push none else gmap := gmap.push (some k); k := k + 1
  let goals := (Array.range G).filter (!dg[·]!) |>.map fun g =>
    let gp := F.goals[g]!
    { gp with hyps := gp.hyps.filterMap (cmap[·]!) }
  let clauses := (Array.range C).filter (!dc[·]!) |>.map fun c =>
    let cl := F.clauses[c]!
    { cl with prems := cl.prems.map (gmap[·]!.get!), dataPos := cl.dataPos.map fun (b, g) => (b, gmap[g]!.get!),
              localOf := cl.localOf.map (gmap[·]!.get!),
              induct := cl.induct.map fun (g, b) => (gmap[g]!.get!, b) }
  -- variables of what is removed
  let mut gone : Std.HashSet String := {}
  for c in [0:C] do
    if dc[c]! then for v in F.clauses[c]!.vars do gone := gone.insert v
  for g in [0:G] do
    if dg[g]! then for v in F.goals[g]!.eig do gone := gone.insert v
  let keptGround := (goals.map (·.tgt) ++ clauses.map (·.head) ++ clauses.filterMap (·.dataVal)).foldl
    Rules.groundSubterms {}
  -- 9b: case positions are never removed (no generated rule has cases); their clause ids follow
  let remapR := fun (r : ReEntry) => { r with goal := (gmap[r.goal]!).getD r.goal }
  let cases := F.cases.map fun cp =>
    let hs := cp.hyps.filterMap (cmap[·]!)
    { cp with elim := (cmap[cp.elim]!).getD cp.elim, hyps := hs, reentry := cp.reentry.map remapR }
  return ({ F with goals, clauses, cases, varTypes := F.varTypes.filter (!gone.contains ·.1),
                   levelVars := F.levelVars.filter (!gone.contains ·),
                   groundTypes := F.groundTypes.filter (keptGround.contains ·.1) }, cmap, gmap)

end Forest
/-! ## 9b: elimination clauses on a pure forest (the differential tests)

The compiler (`SolveBySat.Compile`) makes elimination clauses and case positions from Lean expressions.
`Forest.addCases` makes the same structure on a forest built from `GoalT`/`ClauseT` trees, from a
splitting oracle on head templates, so that the encoder and `Reference` can be compared on it
(`Test/M9bDiff.lean`). For each clause whose head splits, the elimination clause is a copy of the clause
with fresh variables and fresh copies of its premise positions (their local clauses included), no head,
and one case position per case. The case position copies the elimination clause's frame, except the
root eigenvariables `rootEigs` (fix 1 of M9_PLAN amendment 6.5; with `copies := false` nothing is
copied: the mutation check of fix 1). Each case hypothesis is a clause with no variables and no
premises, local to its case position; it is split again if its head splits. With `falso`, the global
clause `False.elim` with the premise `c:False`. -/

/-- How a head splits: the kind, and for each case whether it binds an eigenvariable (`Exists.elim`) and
the case hypothesis's head over the clause's frame, as a function of the eigenvariable's term. -/
structure CaseSplit where
  kind : ElimKind
  cases : Array (Bool × (Term → Term))

namespace Forest

private structure CaseSt where
  F : Forest
  k : Nat := 0

private abbrev CaseM := StateM CaseSt

private def freshName (base : String) : CaseM String :=
  modifyGet fun s => (s!"{base}'{s.k}", { s with k := s.k + 1 })

private def pushVarType (v v' : String) (σ : Std.HashMap String Term) : CaseM Unit :=
  modify fun s => match s.F.varTypes.find? (·.1 == v) with
    | some (_, t) => { s with F := { s.F with varTypes := s.F.varTypes.push (v', t.map (·.subst (σ[·]?))) } }
    | none => s

mutual
/-- Copy goal position `g` under the renaming `σ`, its eigenvariables and local clauses renamed afresh. -/
private partial def cloneGoal (g : Nat) (σ : Std.HashMap String Term) (todo : Array Nat) :
    CaseM (Nat × Array Nat) := do
  let gp := (← get).F.goals[g]!
  let mut σ := σ
  let mut eig := #[]
  for b in gp.eig do
    let b' ← freshName b
    σ := σ.insert b (.var b')
    pushVarType b b' σ
    eig := eig.push b'
  let σf := σ
  let id := (← get).F.goals.size
  let env := sortStrs (gp.env.map fun v => match σf[v]? with | some (Term.var w) => w | _ => v)
  let gnew : GoalPos := { gp with tgt := gp.tgt.subst (σf[·]?), eig, hyps := #[], env,
                                  tgtTypes := gp.tgtTypes.map fun (p, t) => (p, t.map (·.subst (σf[·]?))) }
  modify fun s => { s with F := { s.F with goals := s.F.goals.push gnew } }
  let F0 := (← get).F
  let locals := (Array.range F0.clauses.size).filter fun c => F0.clauses[c]!.localOf == some g
  let mut todo := todo
  let mut hs := #[]
  for c in locals do
    let (c', t) ← cloneClause c σf (some id) none todo
    todo := t
    hs := hs.push c'
  modify fun s => { s with F := { s.F with goals := s.F.goals.modify id fun gp => { gp with hyps := hs } } }
  return (id, todo)

/-- Copy clause `c` under `σ`, with fresh variables, local to `localOf`/`caseOf`. -/
private partial def cloneClause (c : Nat) (σ : Std.HashMap String Term) (localOf caseOf : Option Nat)
    (todo : Array Nat) : CaseM (Nat × Array Nat) := do
  let cl := (← get).F.clauses[c]!
  let mut σ := σ
  let mut vars := #[]
  for v in cl.vars do
    let v' ← freshName v
    σ := σ.insert v (.var v')
    pushVarType v v' σ
    vars := vars.push v'
  let σf := σ
  let id := (← get).F.clauses.size
  let env := sortStrs (cl.env.map fun v => match σf[v]? with | some (Term.var w) => w | _ => v)
  let cnew : Clause := { cl with head := cl.head.subst (σf[·]?), vars, prems := #[], env, localOf, caseOf,
                                 headTypes := cl.headTypes.map fun (p, t) => (p, t.map (·.subst (σf[·]?))) }
  modify fun s => { s with F := { s.F with clauses := s.F.clauses.push cnew } }
  let mut todo := todo.push id
  let mut ps := #[]
  for p in cl.prems do
    let (p', t) ← cloneGoal p σf todo
    todo := t
    ps := ps.push p'
  modify fun s => { s with F := { s.F with clauses := s.F.clauses.modify id fun cl => { cl with prems := ps } } }
  return (id, todo)
end

/-- Add elimination clauses, case positions and case hypotheses (see above). -/
partial def addCases (F : Forest) (split : Term → Option CaseSplit) (rootEigs : Array String)
    (falso : Bool := true) (copies : Bool := true) : Forest := Id.run do
  let todo0 := (Array.range F.clauses.size).filter fun c =>
    let cl := F.clauses[c]!
    !cl.builtin && cl.dataVal.isNone && cl.elim.isNone
  let go : CaseM Unit := do
    let mut todo := todo0
    let mut i := 0
    while i < todo.size do
      let c := todo[i]!
      i := i + 1
      let cl := (← get).F.clauses[c]!
      let some sp := split cl.head | continue
      -- the elimination clause: a copy of c with no head
      let (e, t) ← cloneClause c {} cl.localOf cl.caseOf todo
      todo := t
      let ecl := (← get).F.clauses[e]!
      -- c's variables, by position, are e's
      let σc : Std.HashMap String Term :=
        (cl.vars.zip ecl.vars).foldl (fun m (v, w) => m.insert v (.var w)) {}
      let mut cases := #[]
      for h : ci in [0:sp.cases.size] do
        let (hasEig, mkHyp) := sp.cases[ci]
        let j := (← get).F.cases.size
        let frame := (ecl.env ++ ecl.vars).map fun v =>
          (if !copies || rootEigs.contains v then v else s!"{v}~{j}", v)
        for (v', v) in frame do
          if v' != v then pushVarType v v' {}
        let fm : Std.HashMap String Term := frame.foldl (fun m (v', v) => m.insert v (.var v')) {}
        let eig := if hasEig then #[s!"x~{j}"] else #[]
        let hd := ((mkHyp (.var s!"x~{j}")).subst (σc[·]?)).subst (fm[·]?)
        let hid := (← get).F.clauses.size
        let cp : CasePos := { elim := e, idx := ci, frame, eig, hyps := #[hid] }
        modify fun s => { s with F := { s.F with
          cases := s.F.cases.push cp,
          clauses := s.F.clauses.push { name := s!"{ecl.name}.case{ci}", head := hd, vars := #[], prems := #[],
                                        env := cp.env, localOf := none, caseOf := some j } } }
        todo := todo.push hid
        cases := cases.push j
      let casesF := cases
      modify fun s => { s with F := { s.F with
        clauses := s.F.clauses.modify e fun ec =>
          { ec with name := s!"{cl.name}.{sp.kind.name}", head := .app s!"elim:{sp.kind.name}" #[],
                    elim := some sp.kind, cases := casesF } } }
      -- the elimination clause is in its position's context, like the clause it is made from
      modify fun s => { s with F := match cl.localOf, cl.caseOf with
        | some g, _ => { s.F with goals := s.F.goals.modify g fun gp => { gp with hyps := gp.hyps.push e } }
        | none, some j => { s.F with cases := s.F.cases.modify j fun cp => { cp with hyps := cp.hyps.push e } }
        | none, none => s.F }
    if falso then
      modify fun s =>
        let gid := s.F.goals.size
        { s with F := { s.F with
          goals := s.F.goals.push { tgt := .app "c:False" #[], eig := #[], hyps := #[], env := #[] },
          clauses := s.F.clauses.push { name := "False.elim", head := .app "elim:False.elim" #[], vars := #[],
                                        prems := #[gid], env := #[], localOf := none, elim := some .falso } } }
  return (go.run { F }).2.F

/-! ## 9b-2 (M9_PLAN 6.12, 6.13): excluded middle and proof by contradiction -/

/-- The scope of an excluded-middle clause (M9_PLAN 6.12, fix A of 6.13). -/
inductive EmScope where
  | global
  | goal (g : Nat)
  | case (j : Nat)
  deriving BEq, Repr, Inhabited

def falseTerm : Term := .app "c:False" #[]
def trueTerm : Term := .app "c:True" #[]

/-- The frame of a scope: a goal position's goal frame, a case position's Env. -/
def EmScope.frame (F : Forest) : EmScope → Array String
  | .global => #[]
  | .goal g => F.goalFrame g
  | .case j => sortStrs F.cases[j]!.env

/-- 9b-2: the static variables that a scope owns: a goal position its eigenvariables; a case position its copies
(not a root eigenvariable, which keeps its name), its `∃` eigenvariable and its fields. -/
def emOwners (F : Forest) : Std.HashMap String EmScope := Id.run do
  let mut m : Std.HashMap String EmScope := {}
  for h : g in [0:F.goals.size] do
    for b in F.goals[g].eig do m := m.insert b (.goal g)
  for h : j in [0:F.cases.size] do
    let cp := F.cases[j]
    for b in cp.eig do m := m.insert b (.case j)
    for (c, v) in cp.frame do
      if c != v then m := m.insert c (.case j)
  return m

/-- 9b-2 (M9_PLAN 6.12, fix A of 6.13): the `byCases` candidates of a forest, with their scopes. The templates are
the targets of the proposition positions and the heads of the clauses that are not elimination, data or built-in
clauses (a built-in clause's head is its position's target). A template is kept if every variable it has is owned
by a scope (so it has no clause or level variable) and it is not `True` or `False`; templates are deduplicated by
equality, first occurrence first. Its scope is the innermost one whose own variables it uses: global if it is
ground, else the owner whose frame contains all its variables. -/
def emCandidates (F : Forest) : Array (Term × EmScope) := Id.run do
  let owners := emOwners F
  let mut ts : Array Term := #[]
  for g in F.goals do
    if g.dataVar.isNone then ts := ts.push g.tgt
  for c in F.clauses do
    if c.elim.isNone && c.dataVal.isNone && !c.builtin then ts := ts.push c.head
  let mut seen : Std.HashSet Term := {}
  let mut out := #[]
  for t in ts do
    if t == falseTerm || t == trueTerm || seen.contains t then continue
    seen := seen.insert t
    let vs := t.varsOf.toArray
    if vs.isEmpty then out := out.push (t, .global); continue
    let some os := vs.mapM (owners[·]?) | continue
    match os.find? (fun o => vs.all (EmScope.frame F o).contains) with
    | some o => out := out.push (t, o)
    | none => pure ()
  return out

/-- 9b-2: the hypothesis position of an excluded-middle clause local to goal position `g` (9c's `hypPos`): one
more than the index, among g's own binders, of the last one it uses, so that 9c's rule lets `u` name a re-entry
child at or before it. -/
def emHypPos (F : Forest) (g : Nat) (t : Term) : Nat :=
  let own := t.varsOf.toArray.filter F.goals[g]!.eig.contains
  1 + own.foldl (fun m v => max m (F.eigIndex g v)) 0

/-- 9b-2 (pure, for test forests): the excluded-middle clause `p ∨ ¬p` of each candidate, in its scope, and its
elimination clause (9b's `Or.elim`, with the copies of fix 1): case 1 has the hypothesis `p′`, case 2 the clause
`False ← p′`. The compiler builds the same objects from Lean expressions. `rootEigs` keep their names. -/
def addEm (F : Forest) (rootEigs : Array String) : Forest := Id.run do
  let cands := F.emCandidates
  let mut F := F
  let tyOf := fun (F : Forest) (v : String) => (F.varTypes.find? (·.1 == v)).bind (·.2)
  for h : k in [0:cands.size] do
    let (p, sc) := cands[k]
    let env := sc.frame F
    let (localOf, caseOf) : Option Nat × Option Nat := match sc with
      | .global => (none, none) | .goal g => (some g, none) | .case j => (none, some j)
    let hp := match sc with | .goal g => some (F.emHypPos g p) | _ => none
    let ecl := F.clauses.size
    let notP := Term.app "pi" #[p, falseTerm]
    F := { F with clauses := F.clauses.push { name := s!"em{k}", head := .app "c:Or" #[p, notP], vars := #[],
                                               prems := #[], env, localOf, caseOf, hypPos := hp } }
    -- the ids: E_p, the two case hypotheses, then the elimination clause
    let eid := ecl + 3
    let mut cases := #[]
    for i in [0:2] do
      let j := F.cases.size
      let frame := env.map fun v => (if rootEigs.contains v then v else s!"{v}~em{k}.{i}", v)
      let fm : Std.HashMap String Term := frame.foldl (fun m (c, v) => if c == v then m else m.insert v (.var c)) {}
      for (c, v) in frame do
        if c != v then F := { F with varTypes := F.varTypes.push (c, (tyOf F v).map (·.subst (fm[·]?))) }
      let p' := p.subst (fm[·]?)
      let cp : CasePos := { elim := eid, idx := i, frame }
      let cenv := sortStrs cp.env
      let hid := F.clauses.size
      if i == 0 then
        F := { F with cases := F.cases.push { cp with hyps := #[hid] },
                      clauses := F.clauses.push { name := s!"em{k}.case1", head := p', vars := #[], prems := #[],
                                                  env := cenv, localOf := none, caseOf := some j } }
      else
        let gq := F.goals.size
        F := { F with cases := F.cases.push { cp with hyps := #[hid] },
                      goals := F.goals.push { tgt := p', eig := #[], hyps := #[], env := cenv },
                      clauses := F.clauses.push { name := s!"em{k}.case2", head := falseTerm, vars := #[],
                                                  prems := #[gq], env := cenv, localOf := none, caseOf := some j } }
      cases := cases.push j
    F := { F with clauses := F.clauses.push { name := s!"em{k}.Or.elim", head := .app "elim:Or.elim" #[], vars := #[],
                                               prems := #[], env, localOf, caseOf, elim := some .or, cases,
                                               hypPos := hp } }
    let eid' := eid
    match sc with
    | .goal g => F := { F with goals := F.goals.modify g fun gp => { gp with hyps := gp.hyps ++ #[ecl, eid'] } }
    | .case j => F := { F with cases := F.cases.modify j fun cp => { cp with hyps := cp.hyps ++ #[ecl, eid'] } }
    | .global => pure ()
  return F

/-- 9b-2 (M9_PLAN 6.12, fix B of 6.13): for each proposition position g whose target is not `False`, the
contradiction rule k_g (a built-in clause of g, head tgt(g), premise F_g), the position F_g (target `False`, env the
goal frame of g, one Prop binder) and its hypothesis `¬tgt(g)` (head `False`, its premise g itself, resumed).
Returns the forest and `(g, k_g, F_g, ¬tgt(g))` for each. -/
def addContra (F : Forest) : Forest × Array (Nat × Nat × Nat × Nat) := Id.run do
  let G0 := F.goals.size
  let mut F := F
  let mut out := #[]
  for g in [0:G0] do
    let gp := F.goals[g]!
    if gp.dataVar.isSome || gp.tgt == falseTerm then continue
    let frame := F.goalFrame g
    let fg := F.goals.size
    let kid := F.clauses.size
    let hid := kid + 1
    F := { F with
      goals := F.goals.push { tgt := falseTerm, eig := #[], hyps := #[hid], env := frame },
      clauses := F.clauses.push { name := s!"byContra@{g}", head := gp.tgt, vars := #[], prems := #[fg], env := frame,
                                  localOf := some g, headTypes := gp.tgtTypes, builtin := true, contra := some g }
                  |>.push { name := s!"¬tgt@{g}", head := falseTerm, vars := #[], prems := #[g], env := frame,
                            localOf := some fg, resumes := true, hypPos := some 0 } }
    out := out.push (g, kid, fg, hid)
  return (F, out)

end Forest

end SolveBySat
