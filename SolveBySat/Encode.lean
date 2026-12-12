/-
SolveBySat.Encode: the clause families of SPEC §6 (6.1 to 6.8, with typing and levels).

A port of `encode` in `reference/enc.py`. Families are emitted in the prototype's order
and labels are allocated lazily as there, so variable and clause counts agree with the
prototype on the same forest (checked in Test/M1.lean against numbers produced by
`reference/enc.py`). Pure: no `Lean.Meta`.
-/
import SolveBySat.Forest
import SolveBySat.CNF
import Std.Data.HashMap

namespace SolveBySat

open CNF

structure EncodeOptions where
  /-- Family 6.8. Switched off in the differential test, as in `diff.py`. -/
  groundness : Bool := true
  /-- The scope clauses of 6.7. Switched off only by the mutation check. -/
  scope : Bool := true
  /-- The occurs check of 6.7. Switched off only by the mutation check. -/
  occurs : Bool := true
  /-- Use the prototype's rank width `N·(d+1)` instead of the default
  `N·(most rigid positions in a target + most in a head) + largest ground height`.
  Only the size cross-check against the prototype sets this. -/
  protoRank : Bool := false
  /-- The static half of the typing rule of 6.8: drop a grounding candidate when its type
  and the variable's type are both closed and differ. -/
  staticTyping : Bool := true
  /-- The typing clause of 6.8: `sv ⇒ L(type of b) = L(type of o)` when both types are
  known and not both closed (or both closed and `staticTyping` is off). -/
  typingClause : Bool := true
  /-- The `open` label bit (§5.3). Switched off only by the mutation check. -/
  openBit : Bool := true
  /-- The static filter of 6.9: proof clauses only at proposition positions, data clauses
  only at data positions. Switched off only by the mutation check. -/
  dataFilter : Bool := true
  -- Refinements of SPEC §6.10 and the ladder at-most-one (milestone 6). Each can be
  -- switched off on its own; `EncodeOptions.allOff` switches all of them off.
  /-- Symmetry breaking: breadth-first numbering of the nodes. -/
  symmetry : Bool := true
  /-- Pair pruning: a decomposition pair whose templates do not unify (variables renamed
  apart) only gets a clause saying that the two labels differ in their idx field. -/
  pairPruning : Bool := true
  /-- Candidate pruning: a grounding candidate whose type does not unify with the
  variable's type (variables renamed apart) is dropped. -/
  candidatePruning : Bool := true
  /-- Frame pruning: a link copies only the variables that occur below the child (or in
  the local clause), not the whole frame. -/
  framePruning : Bool := true
  /-- The ladder (sequential) at-most-one encoding for 6 or more literals. -/
  ladderAmo : Bool := true
  /-- Count variables and clauses per family without storing the clauses (milestone 7c,
  EVAL_PLAN §4.1 and §10.9). The encoding is built exactly as otherwise; the resulting
  `cnf.clauses` is empty, so it cannot be solved. Only the measurement harness sets it. -/
  countOnly : Bool := false
  -- Refinements of milestone 8 (M8_PLAN section 3). Exact reductions, each a flag.
  /-- R1, node–clause bounds (M8_PLAN 3.4): from the least depth d(g) of a goal position
  (with the scope term e(c) of a local clause) and its least proof size s(g), `gp(α, g)` and
  `cl(α, c)` are false in every model unless d ≤ α and α + s ≤ N. Those literals get unit
  clauses and are folded as constant false; their objects, labels and clauses are never built.
  If s(root) > N the CNF is the empty clause (the early exit). On by default since 8c-1
  (M8_PLAN amendment 4.4). -/
  nodeBounds : Bool := true
  /-- R2, exclusive pairs (M8_PLAN 3.5): no decomposition clauses and no pair-pruning clause for
  two objects at the same node whose activation literals are two different members of one
  at-most-one group (`cl(α, ·)` or `gp(α, ·)`): they are never active together. On by default
  since 8c-1 (M8_PLAN amendment 4.4). -/
  exclusivePairs : Bool := true
  /-- The scope term e(c) of R1. Switched off only by the mutation check (it only weakens the
  bounds). -/
  boundsScope : Bool := true
  /-- Mutation check only: R1's size bound tightened by one (`α + s ≤ N − 1`), which is unsound. -/
  boundsTight : Bool := false
  /-- Mutation check only: R2 also applied to a goal object and a head object at the same node
  (`gp(α, g)` with `cl(α, c)`), which can be active together; unsound. -/
  exclusiveMutant : Bool := false
  -- 9b (M9_PLAN 5.2): mutation checks only, each unsound or incomplete
  /-- The resume clauses `r(α, β) ∧ gp(α, g) ⇒ gp(β, g)` and the resume links dropped. -/
  resumeMutant : Bool := false
  /-- The eigenvariable constraint of 6.7 without its condition `¬rs(β)` (also at resuming nodes). -/
  eigUncondMutant : Bool := false
  /-- The eigenvariable code of a case position's `x` dropped. -/
  caseEigMutant : Bool := false
  /-- The clause `u(δ, γ) ∧ cl(δ, c) ⇒ ¬rs(γ)` of 6.3 dropped: `u` may name a resuming node. -/
  resumeIntroMutant : Bool := false
  -- 9c (M9_PLAN 6.8, "Mutation checks"): each unsound or incomplete
  /-- A re-entry child's slot of its binder linked to the parent's, instead of set to the case's term. -/
  reentryLinkMutant : Bool := false
  /-- A re-entry child's binders after its binder linked to the parent's, instead of fresh eigenvariables. -/
  reentryFreshMutant : Bool := false
  /-- The clause `cl(α, e) ⇒ ¬sb(α, b)` dropped: a rule may apply where its binder's slot holds a substituted term. -/
  substMutant : Bool := false
  -- 9b-2 (M9_PLAN 6.12, 6.13, "Mutation checks"): each unsound or incomplete
  /-- The parent link of `¬tgt(g)`'s resume premise dropped: its child's slots are not linked to the node that
  applied the contradiction rule (they are the case child's own, unconstrained). -/
  contraLinkMutant : Bool := false
  /-- `¬tgt(g)` usable outside its case child: `u` may name any ancestor for it, not one that entered `F_g`. -/
  contraScopeMutant : Bool := false
  /-- The substituted-slot literal (9c's sb) not carried along the resume edge of `¬tgt(g)`'s premise. -/
  contraSbMutant : Bool := false

/-- A named refinement configuration, for testing each refinement on its own: `all`
(the default), `none`, or exactly one of `symmetry`, `pair`, `candidate`, `frame`, `ladder`,
`bounds`, `exclusive` on and the others off. -/
def EncodeOptions.config (name : String) (o : EncodeOptions := {}) : Option EncodeOptions :=
  let off := { o with symmetry := false, pairPruning := false, candidatePruning := false,
                      framePruning := false, ladderAmo := false, nodeBounds := false,
                      exclusivePairs := false }
  match name with
  | "all" => some o
  | "none" => some off
  | "symmetry" => some { off with symmetry := true }
  | "pair" => some { off with pairPruning := true }
  | "candidate" => some { off with candidatePruning := true }
  | "frame" => some { off with framePruning := true }
  | "ladder" => some { off with ladderAmo := true }
  | "bounds" => some { off with nodeBounds := true }
  | "exclusive" => some { off with exclusivePairs := true }
  -- milestone 8 (M8_PLAN 4.4): every other option as given, the milestone 8 flags set
  | "m8off" => some { o with nodeBounds := false, exclusivePairs := false }
  | "r1" => some { o with nodeBounds := true, exclusivePairs := false }
  | "r1r2" => some { o with nodeBounds := true, exclusivePairs := true }
  | _ => none

/-- All refinements off (the milestone 5 encoding): those of milestone 6 and of milestone 8. -/
def EncodeOptions.allOff (o : EncodeOptions := {}) : EncodeOptions :=
  { o with symmetry := false, pairPruning := false, candidatePruning := false,
           framePruning := false, ladderAmo := false, nodeBounds := false, exclusivePairs := false }

/-! ## R1: least depth and least size (M8_PLAN 3.4.1) -/

/-- `c ▷ g`: clause `c` passes the static tests of 6.4 (and 6.9's data filter) for goal position
`g`; a built-in clause matches only the goal position that owns it (6.3). -/
def Forest.canMatch (P : Forest) (dataFilter : Bool) (g c : Nat) : Bool :=
  let G := P.goals[g]!
  let C := P.clauses[c]!
  !(dataFilter && G.dataVar.isSome != C.dataVal.isSome) &&
  -- 9b: an elimination clause has no head and matches every proposition position
  (C.elim.isSome || G.tgt.symKey == C.head.symKey) &&
  (!C.builtin || C.localOf == some g) &&
  -- 9c: an induction clause matches only the goal position of its candidate
  (match C.induct with | some (g', _) => g == g' | none => true)

/-- The fixpoints of R1. `none` is infinity. -/
structure NodeBounds where
  /-- Least depth of a node solving goal position `g`. -/
  d : Array (Option Nat)
  /-- Least number of nodes of a subtree solving `g`. -/
  s : Array (Option Nat)
  /-- Least number of nodes of a subtree applying clause `c`: 1 + Σ s(p) over its premises. -/
  cs : Array (Option Nat)
  /-- Least depth at which clause `c` can be applied: min over `g` with `c ▷ g` of
  max(d(g), e(c)), where e(c) = d(g₀) for a clause local to g₀ and 0 for a global clause. -/
  cd : Array (Option Nat)
  /-- 9b: least depth of a case child of case position `j`: b(e) + 1 for its elimination clause e. -/
  dz : Array (Option Nat) := #[]
  deriving Inhabited

namespace NodeBounds

private def oLt : Option Nat → Option Nat → Bool
  | some x, some y => x < y
  | some _, none => true
  | _, _ => false

private def oMax : Option Nat → Option Nat → Option Nat
  | some x, some y => some (max x y)
  | _, _ => none

/-- Compute d, s, cs and cd (M8_PLAN 3.4.1). `scope := false` drops e(c) (mutation check). -/
def compute (P : Forest) (dataFilter : Bool := true) (scope : Bool := true) : NodeBounds := Id.run do
  let G := P.goals.size
  let C := P.clauses.size
  let mut matchG : Array (Array Nat) := Array.replicate C #[]
  for c in [0:C] do
    for g in [0:G] do
      if P.canMatch dataFilter g c then matchG := matchG.modify c (·.push g)
  -- least depth: a shortest-path fixpoint from infinity, the root at 0
  let mut d : Array (Option Nat) := (Array.range G).map fun g => if g == 0 then some 0 else none
  -- 9b: a case hypothesis (or an elimination clause made from one) is introduced at a case child
  let mut dz : Array (Option Nat) := Array.replicate P.cases.size none
  let e := fun (d dz : Array (Option Nat)) (c : Nat) => match P.clauses[c]!.localOf, P.clauses[c]!.caseOf with
    | some g₀, _ => if scope then d[g₀]! else some 0
    | none, some j => if scope then dz[j]! else some 0
    | none, none => some 0
  let mut ch := true
  while ch do
    ch := false
    for c in [0:C] do
      let base := matchG[c]!.foldl (fun m g => let v := oMax d[g]! (e d dz c); if oLt v m then v else m) none
      let some b := base | continue
      for k in P.clauses[c]!.prems ++ P.clauses[c]!.dataPos.map (·.2) do
        if oLt (some (b + 1)) d[k]! then d := d.set! k (some (b + 1)); ch := true
      for j in P.clauses[c]!.cases do
        if oLt (some (b + 1)) dz[j]! then dz := dz.set! j (some (b + 1)); ch := true
  let cd := (Array.range C).map fun c =>
    matchG[c]!.foldl (fun m g => let v := oMax d[g]! (e d dz c); if oLt v m then v else m) none
  -- least sizes: a least fixpoint by relaxation from infinity (data positions count 0)
  let mut s : Array (Option Nat) := Array.replicate G none
  let mut cs : Array (Option Nat) := Array.replicate C none
  ch := true
  while ch do
    ch := false
    for c in [0:C] do
      -- 9b: each case child counts at least one node (the weak bound of M9_PLAN 5.1)
      let v := P.clauses[c]!.prems.foldl (fun acc p => match acc, s[p]! with
        | some x, some y => some (x + y)
        | _, _ => none) (some (1 + P.clauses[c]!.cases.size))
      if oLt v cs[c]! then cs := cs.set! c v; ch := true
      for g in matchG[c]! do
        if oLt cs[c]! s[g]! then s := s.set! g cs[c]!; ch := true
  return { d, s, cs, cd, dz }

/-- `gp(α, g)` is possible: d(g) ≤ α and α + s(g) ≤ N (with `tight`, ≤ N − 1: mutation only). -/
def gpLive (B : NodeBounds) (N α g : Nat) (tight : Bool := false) : Bool :=
  match B.d[g]!, B.s[g]! with
  | some dg, some sg => dg ≤ α && α + sg + (if tight then 1 else 0) ≤ N
  | _, _ => false

/-- `cl(α, c)` is possible: some g with c ▷ g has max(d(g), e(c)) ≤ α, and α + cs(c) ≤ N. -/
def clLive (B : NodeBounds) (N α c : Nat) (tight : Bool := false) : Bool :=
  match B.cd[c]!, B.cs[c]! with
  | some dc, some sc => dc ≤ α && α + sc + (if tight then 1 else 0) ≤ N
  | _, _ => false

/-- 9b: `zc(β, j)` is possible: d(j) ≤ β. -/
def zcLive (B : NodeBounds) (β j : Nat) : Bool :=
  match B.dz[j]? with
  | some (some dj) => dj ≤ β
  | _ => false

end NodeBounds

/-- R1's bounds under the options (scope term, data filter). -/
def EncodeOptions.bounds (o : EncodeOptions) (P : Forest) : NodeBounds :=
  NodeBounds.compute P o.dataFilter o.boundsScope

inductive Side where
  | goal
  | clause
  deriving BEq, Hashable, Repr, Inhabited

/-- Whose type a type template is: a static variable (its slots are on `side`), or a
template position. -/
inductive TyOwner where
  | var (side : Side) (name : String)
  | pos (side : Side) (tid : Nat) (path : Array Nat)
  /-- A position of the value of data clause `clause`. -/
  | val (clause : Nat) (path : Array Nat)
  deriving BEq, Hashable, Repr, Inhabited

/-- Term objects of SPEC §5.2. -/
inductive Obj where
  /-- A distinct closed ground subterm, shared by all nodes. -/
  | ground (t : Term)
  /-- Node `node`'s copy of the non-ground template position `path` below the atom of
  goal position / clause `tid` (on `side`); `sym` is its head symbol and arity. -/
  | rigid (node : Nat) (side : Side) (tid : Nat) (path : Array Nat) (sym : String × Nat) (opn : Bool)
  /-- The goal or clause slot of static variable `name` at node `node`. -/
  | slot (node : Nat) (side : Side) (name : String)
  /-- Node `node`'s copy of the non-ground position `path` of the type template of `owner`
  (SPEC §6.8: type templates are instantiated per node and labelled like any template).
  Never a grounding candidate. -/
  | trigid (node : Nat) (owner : TyOwner) (path : Array Nat) (sym : String × Nat) (opn : Bool)
  /-- Node `node`'s copy of position `path` of the value of data clause `clause` (SPEC
  §6.9): a per-node rigid object, active only when the node applies the clause, even if
  the value is closed (`path = #[]` is the value itself). A grounding candidate. -/
  | value (node : Nat) (clause : Nat) (path : Array Nat) (sym : String × Nat) (opn : Bool)
  deriving BEq, Hashable, Repr, Inhabited

/-- Structural variables of SPEC §5.1. -/
structure Vars where
  N : Nat
  A : Nat
  act : Array BLit
  /-- `cl[α][c]`. -/
  cl : Array (Array BLit)
  /-- `gp[α][g]`. -/
  gp : Array (Array BLit)
  /-- `y(α, β, k)` for `α < β`, `k < A`. -/
  y : Std.HashMap (Nat × Nat × Nat) BLit
  /-- `anc(γ, β)` for `γ < β`. -/
  anc : Std.HashMap (Nat × Nat) BLit
  /-- `u(β, γ)` for `γ ≤ β`. -/
  u : Std.HashMap (Nat × Nat) BLit
  /-- 9b: `zc[β][j]`, node β is a case child of case position `j` (empty without cases). -/
  zc : Array (Array BLit) := #[]
  /-- 9b: `r(α, β)` for `α < β`, β is a case child of α. -/
  r : Std.HashMap (Nat × Nat) BLit := {}
  /-- 9b: `rs[β]`, node β resumes (constant false at the root). -/
  rs : Array BLit := #[]
  /-- 9c: `sb(β, g, b)`, b's slot at β holds a substituted term (only for the candidates of induction clauses). -/
  sb : Std.HashMap (Nat × Nat × String) BLit := {}
  /-- 9b-2: `rp[β]`, node β is the premise child of a `¬tgt(g)` hypothesis (it resumes g); empty without
  contradiction rules. -/
  rp : Array BLit := #[]
  deriving Inhabited

structure EncodeInfo where
  W : Nat
  SB : Nat
  IB : Nat
  RB : Nat
  pairs : Nat
  rigid : Nat
  ground : Nat
  /-- Rigid objects of type templates. -/
  typeRigid : Nat := 0
  /-- Typing clauses emitted (6.8). -/
  typing : Nat := 0
  /-- R1: s(root) > N, so the CNF is the empty clause and nothing else was encoded. -/
  earlyExit : Bool := false
  /-- R1: s(root), the least number of nodes of any proof (`none`: no proof at any N). -/
  rootSize : Option Nat := none
  /-- R1: the `gp(α, g)` and `cl(α, c)` literals excluded (unit clauses). -/
  gpDead : Nat := 0
  clDead : Nat := 0
  /-- R2: object pairs that got no clause because they are never active together. -/
  exclusiveSkipped : Nat := 0
  deriving Repr, Inhabited

structure Encoding where
  cnf : CNF
  vars : Vars
  info : EncodeInfo
  /-- Groundness witnesses: for `(α, c, b)`, each kept candidate with its `sv` variable
  and whether its type and the variable's type are both known (otherwise no typing clause
  was emitted for the pair, SPEC §6.8 / milestone 4 requirement 2). -/
  sv : Std.HashMap (Nat × Nat × String) (Array (Obj × BLit × Bool)) := {}
  /-- Final label of every object (for tests). -/
  labels : Std.HashMap Obj (Array BLit) := {}
  /-- Number of times a fresh label was allocated for each object (for tests: must be 1). -/
  allocs : Std.HashMap Obj Nat := {}
  deriving Inhabited

/-- Smallest `b` with `2^b ≥ x` (Python `math.ceil(math.log2(x))` for `x ≥ 1`). -/
def clog2 (x : Nat) : Nat := Id.run do
  let mut b := 0
  while 2 ^ b < x do b := b + 1
  return b

namespace Encode

/-- The per-node object graph (enc.py `build`, `children`, `actlit`, `rigid`). -/
structure Struct where
  children : Std.HashMap Obj (Array Obj) := {}
  actlit : Std.HashMap Obj BLit := {}
  rigid : Array Obj := #[]
  /-- Ground objects with children, in creation order (they join decomposition). -/
  groundApps : Array Obj := #[]
  /-- `root[(α, side, id)]`: the argument objects of the atom. -/
  root : Std.HashMap (Nat × Side × Nat) (Array Obj) := {}
  /-- Rigid objects of type templates. -/
  trigid : Array Obj := #[]
  /-- The object standing for the type of `owner` at a node. -/
  tyRoot : Std.HashMap (Nat × TyOwner) Obj := {}
  /-- The value object of data clause `c` at node `a`. -/
  valueRoot : Std.HashMap (Nat × Nat) Obj := {}
  /-- 9c: the object of re-entry position `j`'s term at node `a`. -/
  caseRoot : Std.HashMap (Nat × Nat) Obj := {}

/-- Build node `a`'s objects for the value template of data clause `c`. The value itself is
always a per-node object; its subterms are per-node objects if not ground, shared ground
objects otherwise. -/
partial def buildValue (a c : Nat) (al : BLit) (t : Term) (path : Array Nat) (root : Bool) :
    StateM Struct Obj := do
  match t with
  | .var n => return .slot a .clause n
  | .app s as => do
    if t.isGround && !root then
      let o := Obj.ground t
      unless (← get).children.contains o do
        let mut kids := #[]
        for h : i in [0:as.size] do kids := kids.push (← buildValue a c al as[i] (path.push i) false)
        modify fun S => { S with children := S.children.insert o kids, actlit := S.actlit.insert o .tt,
                                 groundApps := if kids.isEmpty then S.groundApps else S.groundApps.push o }
      return o
    let o := Obj.value a c path (s, as.size) t.isOpen
    let mut kids := #[]
    for h : i in [0:as.size] do kids := kids.push (← buildValue a c al as[i] (path.push i) false)
    modify fun S => { S with children := S.children.insert o kids, actlit := S.actlit.insert o al,
                             rigid := S.rigid.push o }
    return o

/-- Build the objects of a ground term (shared by all nodes). -/
partial def buildGround (t : Term) : StateM Struct Obj := do
  let o := Obj.ground t
  unless (← get).children.contains o do
    let mut kids := #[]
    for a in t.args do kids := kids.push (← buildGround a)
    modify fun S => { S with children := S.children.insert o kids, actlit := S.actlit.insert o .tt,
                             groundApps := if kids.isEmpty then S.groundApps else S.groundApps.push o }
  return o

/-- R1: the shared ground objects that building `t` (an atom argument, a value argument, or a
type template) would create, in the same order, for an owner whose literal is dead. The ground
objects are shared by all nodes, so they are built exactly as without R1. -/
partial def buildGroundParts (t : Term) : StateM Struct Unit := do
  match t with
  | .var _ => pure ()
  | .app _ as =>
    if t.isGround then discard <| buildGround t
    else for a in as do buildGroundParts a

/-- Build node `a`'s objects for the type template `t` of `owner`; variables are the slots
of `side` at `a`, and the objects are active with `al`. -/
partial def buildType (a : Nat) (owner : TyOwner) (side : Side) (al : BLit) (t : Term) (path : Array Nat) :
    StateM Struct Obj := do
  match t with
  | .var n => return .slot a side n
  | .app s as =>
    if t.isGround then buildGround t
    else
      let o := Obj.trigid a owner path (s, as.size) t.isOpen
      let mut kids := #[]
      for h : i in [0:as.size] do kids := kids.push (← buildType a owner side al as[i] (path.push i))
      modify fun S => { S with children := S.children.insert o kids, actlit := S.actlit.insert o al,
                               trigid := S.trigid.push o }
      return o

partial def build (a : Nat) (side : Side) (tid : Nat) (al : BLit) (t : Term) (path : Array Nat) :
    StateM Struct Obj := do
  match t with
  | .var n => return .slot a side n
  | .app s as =>
    if t.isGround then
      let o := Obj.ground t
      unless (← get).children.contains o do
        let mut kids := #[]
        for h : i in [0:as.size] do kids := kids.push (← build a side tid al as[i] (path.push i))
        modify fun S => { S with children := S.children.insert o kids, actlit := S.actlit.insert o .tt,
                                 groundApps := if kids.isEmpty then S.groundApps else S.groundApps.push o }
      return o
    else
      let o := Obj.rigid a side tid path (s, as.size) t.isOpen
      let mut kids := #[]
      for h : i in [0:as.size] do kids := kids.push (← build a side tid al as[i] (path.push i))
      modify fun S => { S with children := S.children.insert o kids, actlit := S.actlit.insert o al,
                               rigid := S.rigid.push o }
      return o

/-- Static label layout (SPEC §5.3; untyped, so no `open` bit yet). -/
structure Layout where
  N : Nat
  SB : Nat
  IB : Nat
  RB : Nat
  syms : Std.HashMap (Option (String × Nat)) Nat
  groundIds : Std.HashMap Term Nat
  /-- Width of the `open` field: 1 if some template has an open subterm, else 0 (the bit
  would be the constant 0 everywhere and is folded away; M1 forests keep their sizes). -/
  OB : Nat := 0
  W : Nat := SB + IB + RB + N + OB

def Layout.rank (L : Layout) (l : Array BLit) : Array BLit := l.extract (L.SB + L.IB) (L.SB + L.IB + L.RB)
def Layout.esc (L : Layout) (l : Array BLit) : Array BLit := l.extract (L.SB + L.IB + L.RB) (L.SB + L.IB + L.RB + L.N)
/-- The constant `open` field. -/
def Layout.openBits (L : Layout) (b : Bool) : Array BLit := Array.replicate L.OB (BLit.const b)

structure LabState where
  labels : Std.HashMap Obj (Array BLit) := {}
  allocs : Std.HashMap Obj Nat := {}

/-- The encoder's monad over a base monad `μ` (10d-fix: `Id`, or `StopIO` for an encoding that can be stopped). -/
abbrev EncT (μ : Type → Type) := StateT LabState (CnfT μ)
abbrev EncM := EncT Id

/-- The label of an object, allocated on first use and cached (enc.py `lab`). Every branch
below must fall through to the cache insert; the allocation count is checked by a test. -/
def lab {μ : Type → Type} [Monad μ] [MonadEncStop μ] (L : Layout) (o : Obj) : EncT μ (Array BLit) := do
  if let some l := (← get).labels[o]? then return l
  modify fun st => { st with allocs := st.allocs.insert o (st.allocs.getD o 0 + 1) }
  let l ← match o with
    | .ground t =>
      pure (constBits L.syms[t.symKey]! L.SB ++ constBits L.groundIds[t]! L.IB ++
        constBits t.height L.RB ++ Array.replicate L.N BLit.ff ++ L.openBits t.isOpen)
    | .rigid _ _ _ _ sym opn | .trigid _ _ _ sym opn | .value _ _ _ sym opn =>
      pure (constBits L.syms[some sym]! L.SB ++ (← (newLitsT (L.IB + L.RB + L.N) : CnfT μ _)) ++ L.openBits opn)
    | .slot .. => pure ((← (newLitsT (L.W - L.OB) : CnfT μ _)) ++ L.openBits false)
  modify fun st => { st with labels := st.labels.insert o l }
  return l

end Encode

open Encode in
/-- Encode the forest with node bound `N` (SPEC §6.1 to 6.8; enc.py `encode`), in a base monad `μ`: `encode` below
runs it in `Id`; `encodeStop` in `StopIO`, where it stops when its check says so (10d-fix, M10_PLAN 7.5). The clauses
are the same in either. -/
def encodeT {μ : Type → Type} [Monad μ] [MonadEncStop μ] (P : Forest) (N : Nat) (opts : EncodeOptions := {}) :
    μ Encoding := do
  -- 10d-fix: the CNF builders at the base monad `μ`, so that they lift into `EncT μ` as they did into `EncM`
  let setFamily : String → CnfT μ Unit := CNF.setFamilyT
  let addClause : Array BLit → CnfT μ Unit := CNF.addClauseT
  let kill : BLit → CnfT μ BLit := CNF.killT
  let eqUnder : Array BLit → Array BLit → Array BLit → CnfT μ Unit := CNF.eqUnderT
  let ltUnder : Array BLit → Array BLit → Array BLit → CnfT μ Unit := CNF.ltUnderT
  let amo : Array BLit → Bool → CnfT μ Unit := fun ls ladder => CNF.amoT ls ladder
  let newLit : CnfT μ BLit := CNF.newLitT
  let newLits : Nat → CnfT μ (Array BLit) := CNF.newLitsT
  let C := P.clauses.size
  let G := P.goals.size
  let A := P.maxPrems
  -- 9b: case positions, the case indices in use, and the eigenvariables of case positions
  let J := P.cases.size
  let caseEigs := P.caseEigs
  -- 9c: re-entry positions (j, g, b) and the candidates (g, b) of induction clauses
  let RE := P.reentries
  let cands : Array (Nat × String) := P.clauses.foldl (fun acc c => match c.induct with
    | some k => if acc.contains k then acc else acc.push k
    | none => acc) #[]
  let eigIdx := fun (g : Nat) (b : String) => P.eigIndex g b
  -- 9b-2: the hypotheses `¬tgt(g)` (their premise resumes g), and whether rs is needed
  let contraHyps : Array Nat := (Array.range C).filter (P.clauses[·]!.resumes)
  let hasContra := !contraHyps.isEmpty
  let resumeLits := J > 0 || hasContra
  -- R1 (M8_PLAN 3.4): the bounds; the early exit when s(root) > N
  let NB : Option NodeBounds := if opts.nodeBounds then some (opts.bounds P) else none
  if let some B := NB then
    if !B.gpLive N 0 0 opts.boundsTight then
      let ((), F) ← buildCNFT (do setFamily "11 node bounds"; addClause #[]) { countOnly := opts.countOnly }
      return { cnf := F, vars := default,
               info := { W := 0, SB := 0, IB := 0, RB := 0, pairs := 0, rigid := 0, ground := 0,
                         earlyExit := true, rootSize := B.s[0]? |>.join } }
  -- structural variables, allocated in the prototype's order
  let go : CnfT μ Vars := do
    let cl ← (List.range N).toArray.mapM fun _ => newLits C
    let gp ← (List.range N).toArray.mapM fun _ => newLits G
    let act ← newLits N
    let mut y := {}
    for a in [0:N] do
      for b in [a+1:N] do
        for k in [0:A] do y := y.insert (a, b, k) (← newLit)
    let mut anc := {}
    for g in [0:N] do
      for b in [g+1:N] do anc := anc.insert (g, b) (← newLit)
    let mut u := {}
    for b in [0:N] do
      for g in [0:b+1] do u := u.insert (b, g) (← newLit)
    -- 9b: case children (only when the forest has case positions)
    let mut zc : Array (Array BLit) := #[]
    let mut r : Std.HashMap (Nat × Nat) BLit := {}
    let mut rs : Array BLit := #[]
    if J > 0 then
      zc ← (List.range N).toArray.mapM fun _ => newLits J
      for a in [0:N] do
        for b in [a+1:N] do r := r.insert (a, b) (← newLit)
      rs := #[BLit.ff] ++ (← newLits (N - 1))
    -- 9b-2: rs is also needed with contradiction rules only (after 9b's literals, so with cases the order is kept)
    if J == 0 && hasContra then
      rs := #[BLit.ff] ++ (← newLits (N - 1))
    let mut rp : Array BLit := #[]
    if hasContra then rp := #[BLit.ff] ++ (← newLits (N - 1))
    -- 9c: sb, per node and candidate
    let mut sb : Std.HashMap (Nat × Nat × String) BLit := {}
    for a in [0:N] do
      for (g, b) in cands do sb := sb.insert (a, g, b) (← newLit)
    -- R1: the dead `cl` and `gp` literals get a unit clause and become the constant false
    let mut cl := cl
    let mut gp := gp
    if let some B := NB then
      setFamily "11 node bounds"
      for a in [0:N] do
        for c in [0:C] do
          unless B.clLive N a c opts.boundsTight do
            let l ← kill cl[a]![c]!
            cl := cl.modify a fun r => r.set! c l
        for g in [0:G] do
          unless B.gpLive N a g opts.boundsTight do
            let l ← kill gp[a]![g]!
            gp := gp.modify a fun r => r.set! g l
        for j in [0:J] do
          unless B.zcLive a j do
            let l ← kill zc[a]![j]!
            zc := zc.modify a fun r => r.set! j l
    return { N, A, act, cl, gp, y, anc, u, zc, r, rs, sb, rp }
  let (V, F0) ← buildCNFT go { countOnly := opts.countOnly }
  let act := V.act
  let cl := V.cl
  let gp := V.gp
  let y := fun a b k => V.y[(a, b, k)]!
  let anc := fun g b => V.anc[(g, b)]!
  let u := fun b g => V.u[(b, g)]!
  let zc := V.zc
  let rr := fun a b => V.r[(a, b)]!
  let rs := V.rs
  let sbl := fun a g b => V.sb[(a, g, b)]!
  let rp := V.rp
  -- the elimination clauses with case k as a case index, for each case index k
  let mut caseIdx : Std.HashMap Nat (Array Nat) := {}
  for h : c in [0:C] do
    for i in [0:P.clauses[c].cases.size] do
      let k := P.caseIndex c i
      caseIdx := caseIdx.insert k ((caseIdx.getD k #[]).push c)
  let caseKs := caseIdx.toArray.map (·.1) |>.qsort (· < ·)
  -- type templates (6.8) and kinds
  let varTypes : Std.HashMap String (Option Term) := P.varTypes.foldl (fun m (b, t) => m.insert b t) {}
  let groundTypes : Std.HashMap Term (Option Term) := P.groundTypes.foldl (fun m (g, t) => m.insert g t) {}
  let mut posTypes : Std.HashMap (Side × Nat × Array Nat) (Option Term) := {}
  for h : g in [0:G] do
    for (p, t) in P.goals[g]!.tgtTypes do posTypes := posTypes.insert (.goal, g, p) t
  for h : c in [0:C] do
    for (p, t) in P.clauses[c]!.headTypes do posTypes := posTypes.insert (.clause, c, p) t
  -- 9c: the positions of a re-entry position's term, as goal-side template `G + j`
  for (j, _, _) in RE do
    for (p, t) in P.cases[j]!.reentry.get!.termTypes do posTypes := posTypes.insert (.goal, G + j, p) t
  let varType := fun b => (varTypes.get? b).getD none
  let mut valTypes : Std.HashMap (Nat × Array Nat) (Option Term) := {}
  for h : c in [0:C] do
    for (p, t) in P.clauses[c]!.valueTypes do valTypes := valTypes.insert (c, p) t
  let values : Array (Nat × Term) := (Array.range C).filterMap fun c => (P.clauses[c]!.dataVal).map (c, ·)
  let isLevelVar := fun b => P.levelVars.contains b
  -- the typing clause can only be emitted for a pair whose types are not both closed (or
  -- for any pair when the static filter is off); without such a type it is never needed,
  -- and the type templates are left out of the tables (L1 keeps its pre-typing size)
  let someOpenType := P.varTypes.any (fun (_, t) => t.any (!·.isGround)) ||
    posTypes.toArray.any (fun (_, t) => t.any (!·.isGround)) ||
    valTypes.toArray.any (fun (_, t) => t.any (!·.isGround))
  let typingOn := opts.groundness && opts.typingClause && (someOpenType || !opts.staticTyping)
  -- the type templates that take part in the CNF: those of term variables and positions
  let allTypes : Array Term :=
    if !typingOn then #[] else
      (P.varTypes.filterMap (·.2)) ++ (posTypes.toArray.filterMap (·.2)) ++
      (valTypes.toArray.filterMap (·.2)) ++
      (P.groundTypes.filterMap fun (_, t) => t.filter (·.isGround))
  -- static tables: symbols, ground terms (atoms first, in the prototype's order, then
  -- ground terms that occur only in type templates: those are never candidates), widths
  let mut syms : Std.HashMap (Option (String × Nat)) Nat := ({} : Std.HashMap _ _).insert none 0
  let mut groundIds : Std.HashMap Term Nat := {}
  let mut groundList : Array Term := #[]
  let mut nrig := 0
  let mut maxh := 0
  let mut stack : Array Term := #[]
  let atoms := P.goals.map (·.tgt) ++ P.clauses.map (·.head)
  let nv := values.size
  for h : ti in [0:atoms.size + nv + allTypes.size] do
    -- atoms and data values count as "atoms" here: their ground subterms are candidates
    let isAtom := ti < atoms.size + nv
    let t := if ti < atoms.size then atoms[ti]! else if isAtom then values[ti - atoms.size]!.2
      else allTypes[ti - atoms.size - nv]!
    if ti < atoms.size then
      maxh := max maxh t.height
      -- pre-order scan of each argument, as enc.py `scan`
      for x in t.args.reverse do stack := stack.push x
    else if isAtom then
      -- a value is a per-node object; its subterms are scanned like atom arguments
      if !syms.contains t.symKey then syms := syms.insert t.symKey syms.size
      for x in t.args.reverse do stack := stack.push x
    else stack := stack.push t
    while !stack.isEmpty do
      let x := stack.back!
      stack := stack.pop
      if x.isVar then continue
      if !syms.contains x.symKey then syms := syms.insert x.symKey syms.size
      if x.isGround then
        if !groundIds.contains x then
          groundIds := groundIds.insert x groundIds.size
          if isAtom then groundList := groundList.push x
      else if isAtom then nrig := nrig + 1
      for a in x.args.reverse do stack := stack.push a
  -- 9c: a re-entry position's term is scanned like an atom argument (the term itself included: it is the
  -- substituted slot's value, a candidate when ground), after everything else
  for (j, _, _) in RE do
    stack := stack.push P.cases[j]!.reentry.get!.term
    while !stack.isEmpty do
      let x := stack.back!
      stack := stack.pop
      if x.isVar then continue
      if !syms.contains x.symKey then syms := syms.insert x.symKey syms.size
      if x.isGround then
        if !groundIds.contains x then
          groundIds := groundIds.insert x groundIds.size
          groundList := groundList.push x
      else nrig := nrig + 1
      for a in x.args.reverse do stack := stack.push a
  let eigs := P.eigs
  -- per-node object graph: atoms, then (with the typing clause) the type templates of
  -- clause variables, eigenvariables and template positions that are not closed
  let nonGround := fun (t? : Option Term) => match t? with
    | some t => if t.isGround then none else some t
    | none => none
  -- R1: an owner whose literal is the constant false gets no objects of its own, only the
  -- shared ground objects (in the same order, so the ground objects are those without R1)
  let dead := fun (l : BLit) => l == BLit.ff
  -- 10d-fix: the pass is pure per node; the encoder may stop between nodes (M10_PLAN 7.5, decision 3.2)
  let buildNode (a : Nat) : StateM Struct Unit := do
    for h : g in [0:G] do
      let args := P.goals[g]!.tgt.args
      if dead gp[a]![g]! then
        for x in args do buildGroundParts x
        continue
      let mut os := #[]
      for h : i in [0:args.size] do os := os.push (← build a .goal g gp[a]![g]! args[i] #[i])
      modify fun S => { S with root := S.root.insert (a, .goal, g) os }
    for h : c in [0:C] do
      let args := P.clauses[c]!.head.args
      if dead cl[a]![c]! then
        for x in args do buildGroundParts x
        continue
      let mut os := #[]
      for h : i in [0:args.size] do os := os.push (← build a .clause c cl[a]![c]! args[i] #[i])
      modify fun S => { S with root := S.root.insert (a, .clause, c) os }
    for (c, v) in values do
      if dead cl[a]![c]! then
        for x in v.args do buildGroundParts x
        continue
      let o ← buildValue a c cl[a]![c]! v #[] true
      modify fun S => { S with valueRoot := S.valueRoot.insert (a, c) o }
    -- 9c: the term of each re-entry position, at a node that may be its case child (template `G + j`)
    for (j, _, _) in RE do
      let t := P.cases[j]!.reentry.get!.term
      if dead zc[a]![j]! then buildGroundParts t; continue
      let o ← build a .goal (G + j) zc[a]![j]! t #[]
      modify fun S => { S with caseRoot := S.caseRoot.insert (a, j) o }
  let buildRest : StateM Struct Unit := do
    for (t, _) in P.groundTypes do discard <| buildGround t
    if typingOn then
      for t in allTypes do
        if t.isGround then discard <| buildGround t
  let buildTy (a : Nat) : StateM Struct Unit := do
    let addTy (owner : TyOwner) (side : Side) (al : BLit) (T : Term) : StateM Struct Unit := do
      if dead al then buildGroundParts T; return
      let o ← buildType a owner side al T #[]
      modify fun S => { S with tyRoot := S.tyRoot.insert (a, owner) o }
    for h : c in [0:C] do
      for b in P.clauses[c]!.vars do
        if let some T := nonGround (varType b) then addTy (.var .clause b) .clause cl[a]![c]! T
      for (p, t) in P.clauses[c]!.headTypes do
        if let some T := nonGround t then addTy (.pos .clause c p) .clause cl[a]![c]! T
      for (p, t) in P.clauses[c]!.valueTypes do
        if let some T := nonGround t then addTy (.val c p) .clause cl[a]![c]! T
    for h : g in [0:G] do
      for b in P.goals[g]!.eig do
        if let some T := nonGround (varType b) then addTy (.var .goal b) .goal gp[a]![g]! T
      for (p, t) in P.goals[g]!.tgtTypes do
        if let some T := nonGround t then addTy (.pos .goal g p) .goal gp[a]![g]! T
    -- 9b: the eigenvariable of a case position, at its case child
    for (j, b) in caseEigs do
      if let some T := nonGround (varType b) then addTy (.var .goal b) .goal zc[a]![j]! T
    -- 9c: the positions of a re-entry position's term
    for (j, _, _) in RE do
      for (p, t) in P.cases[j]!.reentry.get!.termTypes do
        if let some T := nonGround t then addTy (.pos .goal (G + j) p) .goal zc[a]![j]! T
  let mut S₀ : Struct := {}
  for a in [0:N] do
    MonadEncStop.stopIfAsked
    S₀ := ((buildNode a).run S₀).run.2
  S₀ := (buildRest.run S₀).run.2
  if typingOn then
    for a in [0:N] do
      MonadEncStop.stopIfAsked
      S₀ := ((buildTy a).run S₀).run.2
  let S := S₀
  let SB := max 1 (clog2 (syms.size + 1))
  -- idx: one code per rigid object (N·T in the prototype), ground term and eigenvariable
  let K := S.rigid.size + S.trigid.size + groundIds.size + N * (eigs.size + caseEigs.size) + 1
  let IB := max 1 (clog2 (K + 1))
  -- rank width (NOTES.md, milestones 2 and 4): every active rigid object of a node is a
  -- rigid position of its target or head, or of one of their type templates, so a chain
  -- of rigid classes above the ground terms has at most N·(rt + rh) members.
  let rc := fun (t? : Option Term) => match t? with | some t => t.rigidCount | none => 0
  let tyG := fun (g : GoalPos) => if !typingOn then 0 else
    g.eig.foldl (fun n b => n + rc (varType b)) 0 + g.tgtTypes.foldl (fun n (_, t) => n + rc t) 0
  let tyC := fun (c : Clause) => (if !typingOn then 0 else
    c.vars.foldl (fun n b => n + rc (varType b)) 0 + c.headTypes.foldl (fun n (_, t) => n + rc t) 0 +
    c.valueTypes.foldl (fun n (_, t) => n + rc t) 0) +
    -- a data value: its non-ground positions, and the value itself even if ground
    (match c.dataVal with | some v => v.rigidCount + (if v.isGround then 1 else 0) | none => 0)
  -- 9b: a case child also has the type template of its case eigenvariable
  let tyJ := if !typingOn then 0 else
    P.cases.foldl (fun m cp => max m (cp.eig.foldl (fun n b => n + rc (varType b)) 0)) 0
  -- 9c: a re-entry child also has its term's rigid positions (the term itself if not ground) and their types
  let tyJ := tyJ + RE.foldl (fun m (j, _, _) =>
    let r := P.cases[j]!.reentry.get!
    max m (r.term.rigidCount +
      (if !typingOn then 0 else r.termTypes.foldl (fun n (_, t) => n + rc t) 0))) 0
  let rt := P.goals.foldl (fun m g => max m (g.tgt.args.foldl (· + ·.rigidCount) 0 + tyG g)) 0 + tyJ
  let rh := P.clauses.foldl (fun m c => max m (c.head.args.foldl (· + ·.rigidCount) 0 + tyC c)) 0
  let gh := groundIds.fold (fun m t _ => max m t.height) 0
  let RB := if opts.protoRank then max 1 (clog2 (N * (maxh + 1) + 2))
    else max 1 (clog2 (N * (rt + rh) + gh + 2))
  let anyOpen := (atoms ++ values.map (·.2) ++ allTypes).any (·.hasBVar)
  let L : Layout := { N, SB, IB, RB, syms, groundIds, OB := if anyOpen && opts.openBit then 1 else 0 }
  let W := L.W
  let actlit := fun o => S.actlit[o]!
  let kids := fun o => S.children[o]!
  let slot := fun a side n => Obj.slot a side n
  let neg := BLit.neg
  -- the type of a candidate or variable as (template, object at its node), if known
  let tyObj := fun (a : Nat) (owner : TyOwner) (side : Side) (t? : Option Term) => match t? with
    | none => none
    | some T => match T with
      | .var n => some (T, Obj.slot a side n)
      | _ => if T.isGround then some (T, Obj.ground T) else (S.tyRoot.get? (a, owner)).map (T, ·)
  let candTy : Obj → Option (Term × Obj)
    | .rigid β side tid path _ _ => tyObj β (.pos side tid path) side ((posTypes.get? (side, tid, path)).getD none)
    | .ground t => match (groundTypes.get? t).getD none with
      | some T => if T.isGround then some (T, Obj.ground T) else none
      | none => none
    | .slot β side b => tyObj β (.var side b) side (varType b)
    | .value β c path _ _ => tyObj β (.val c path) .clause ((valTypes.get? (c, path)).getD none)
    | .trigid .. => none
  let (belowG, belowC, belowJ) := if opts.framePruning then P.varsBelowAll else (#[], #[], #[])
  -- the static template of an object (pair pruning, 6.10)
  let subAt := fun (t : Term) (path : Array Nat) => path.foldlM (fun (t : Term) i => t.args[i]?) t
  let ownerType : TyOwner → Option Term
    | .var _ b => varType b
    | .pos side tid p => (posTypes.get? (side, tid, p)).getD none
    | .val c p => (valTypes.get? (c, p)).getD none
  let tmplOf : Obj → Option Term
    | .ground t => some t
    | .rigid _ side tid path _ _ =>
      if side == .goal && tid ≥ G then subAt P.cases[tid - G]!.reentry.get!.term path
      else subAt (if side == .goal then P.goals[tid]!.tgt else P.clauses[tid]!.head) path
    | .trigid _ owner path _ _ => (ownerType owner).bind (subAt · path)
    | .value _ c path _ _ => (P.clauses[c]!.dataVal).bind (subAt · path)
    | .slot .. => none
  let families : EncT μ (Nat × Nat × Std.HashMap (Nat × Nat × String) (Array (Obj × BLit × Bool)) × Nat) := do
    let lab := Encode.lab (μ := μ) L
    -- 6.1 node assignment
    setFamily "1 node assignment"
    for a in [0:N] do
      amo (cl[a]!.filter (!dead ·)) opts.ladderAmo; addClause (#[neg act[a]!] ++ cl[a]!)
      for c in [0:C] do addClause #[neg cl[a]![c]!, act[a]!]
      amo (gp[a]!.filter (!dead ·)) opts.ladderAmo; addClause (#[neg act[a]!] ++ gp[a]!)
      for g in [0:G] do addClause #[neg gp[a]![g]!, act[a]!]
      if a > 0 then addClause #[neg act[a]!, act[a-1]!]
    addClause #[act[0]!]; addClause #[gp[0]![0]!]
    -- 6.2 tree shape
    setFamily "2 tree shape"
    for b in [1:N] do
      let mut ps := #[]
      for a in [0:b] do
        for k in [0:A] do ps := ps.push (y a b k)
      addClause (#[neg act[b]!] ++ ps); amo ps opts.ladderAmo
      for a in [0:b] do
        for k in [0:A] do
          addClause #[neg (y a b k), act[b]!]; addClause #[neg (y a b k), act[a]!]
    for a in [0:N] do
      for k in [0:A] do
        let ys := (Array.range' (a+1) (N-(a+1))).map fun b => y a b k
        amo ys opts.ladderAmo
        for c in [0:C] do
          let prems := P.clauses[c]!.prems
          let dps := P.clauses[c]!.dataPos
          if k < prems.size then
            addClause (#[neg cl[a]![c]!] ++ ys)
            for b in [a+1:N] do addClause #[neg cl[a]![c]!, neg (y a b k), gp[b]![prems[k]!]!]
          else if k < prems.size + dps.size then
            -- a data position (6.9): at most one child, none required
            for b in [a+1:N] do
              addClause #[neg cl[a]![c]!, neg (y a b k), gp[b]![dps[k - prems.size]!.2]!]
          else if k < prems.size + dps.size + P.clauses[c]!.cases.size then
            -- 9b: a case child is required; it is a case child of its position, and it resumes (r)
            let j := P.clauses[c]!.cases[k - prems.size - dps.size]!
            addClause (#[neg cl[a]![c]!] ++ ys)
            for b in [a+1:N] do
              addClause #[neg cl[a]![c]!, neg (y a b k), rr a b]
              addClause #[neg cl[a]![c]!, neg (y a b k), zc[b]![j]!]
          else
            for b in [a+1:N] do addClause #[neg cl[a]![c]!, neg (y a b k)]
    -- 6.10 symmetry breaking: breadth-first numbering. If y(α, β, k) and y(α', β+1, k')
    -- then (α, k) precedes (α', k') lexicographically.
    if opts.symmetry then
      setFamily "10 symmetry breaking"
      for b in [1:N-1] do
        for a in [0:b] do
          for k in [0:A] do
            for a' in [0:a+1] do
              for k' in [0:A] do
                if a' < a || (a' == a && k' < k) then
                  addClause #[neg (y a b k), neg (y a' (b+1) k')]
    -- 6.3 context
    setFamily "3 context (local hypotheses, ancestors)"
    for b in [0:N] do
      amo ((Array.range (b+1)).map fun g => u b g) opts.ladderAmo
      for c in [0:C] do
        match P.clauses[c]!.localOf, P.clauses[c]!.caseOf with
        | none, none => for g in [0:b+1] do addClause #[neg cl[b]![c]!, neg (u b g)]
        | none, some j =>
          -- 9b: a case hypothesis is introduced at a case child of its position, ancestor or self
          addClause (#[neg cl[b]![c]!] ++ (Array.range (b+1)).map fun g => u b g)
          for g in [0:b+1] do addClause #[neg (u b g), neg cl[b]![c]!, zc[g]![j]!]
        | some lg, _ =>
          addClause (#[neg cl[b]![c]!] ++ (Array.range (b+1)).map fun g => u b g)
          -- 9b-2 mutation check: ¬tgt(g) may name any ancestor, not only a node that entered F_g
          unless P.clauses[c]!.resumes && opts.contraScopeMutant do
            for g in [0:b+1] do addClause #[neg (u b g), neg cl[b]![c]!, gp[g]![lg]!]
          -- a built-in rule applies only at the node that owns its goal position
          if P.clauses[c]!.builtin then addClause #[neg cl[b]![c]!, u b b]
          -- 9b: any other local clause names a node that entered its position (fix 2 of 6.5)
          else if resumeLits && !opts.resumeIntroMutant then
            -- 9c: or a re-entry child at a binder before the clause's own binder (it introduced it again)
            let again : Array Nat := match P.clauses[c]!.hypPos with
              | some i => RE.filterMap fun (j, g', b') => if g' == lg && eigIdx g' b' < i then some j else none
              | none => #[]
            for g in [0:b+1] do
              addClause (#[neg (u b g), neg cl[b]![c]!, neg rs[g]!] ++ again.map (zc[g]![·]!))
      for g in [0:b] do addClause #[neg (u b g), anc g b]
    for g in [0:N] do
      for b in [g+1:N] do
        addClause #[neg (anc g b), act[b]!]
        for a in [0:b] do
          for k in [0:A] do
            if a < g then addClause #[neg (anc g b), neg (y a b k)]
            else if a > g then addClause #[neg (anc g b), neg (y a b k), anc g a]
    -- 9b (M9_PLAN 5.1, amendment 6.5): case children. r, rs and zc have exactly their meaning, and a
    -- case child resumes its parent's goal position
    if J > 0 then
      setFamily "12 cases (case children, resume)"
      for b in [1:N] do
        for a in [0:b] do
          addClause (#[neg (rr a b)] ++ caseKs.map (y a b ·))
          for k in caseKs do
            addClause (#[neg (rr a b), neg (y a b k)] ++ (caseIdx.getD k #[]).map (cl[a]![·]!))
          addClause #[neg (rr a b), rs[b]!]
        -- 9b-2: or the premise child of a ¬tgt(g) hypothesis
        addClause (#[neg rs[b]!] ++ (Array.range b).map (rr · b) ++ (if hasContra then #[rp[b]!] else #[]))
      for b in [0:N] do
        for h : j in [0:J] do
          let cp := P.cases[j]
          let k := P.caseIndex cp.elim cp.idx
          addClause (#[neg zc[b]![j]!] ++ (Array.range b).map (y · b k))
          for a in [0:b] do addClause #[neg zc[b]![j]!, neg (y a b k), cl[a]![cp.elim]!]
      unless opts.resumeMutant do
        for b in [1:N] do
          for a in [0:b] do
            for g in [0:G] do
              if P.goals[g]!.dataVar.isSome || dead gp[a]![g]! then continue
              addClause #[neg (rr a b), neg gp[a]![g]!, gp[b]![g]!]
    -- 9b-2 (M9_PLAN 6.12, 6.13): rp has its meaning, and implies rs (with cases off, rs is only rp)
    if hasContra then
      setFamily "15 contradiction (resume through ¬tgt)"
      for b in [1:N] do
        for a in [0:b] do
          for h in contraHyps do addClause #[neg cl[a]![h]!, neg (y a b 0), rp[b]!]
          addClause (#[neg rp[b]!, neg (y a b 0)] ++ contraHyps.map (cl[a]![·]!))
        addClause (#[neg rp[b]!] ++ (Array.range b).map (y · b 0))
        addClause #[neg rp[b]!, rs[b]!]
        if J == 0 then addClause #[neg rs[b]!, rp[b]!]
    -- 6.4 matching
    setFamily "4 matching"
    for a in [0:N] do
      for g in [0:G] do
        for c in [0:C] do
          -- R1: every clause of the pair is conditioned on a constant false literal
          if dead gp[a]![g]! || dead cl[a]![c]! then continue
          let dataGoal := P.goals[g]!.dataVar
          let dataVal := P.clauses[c]!.dataVal
          -- 6.9 static filter: proof clauses only at proposition positions, data clauses only
          -- at data positions
          if opts.dataFilter && dataGoal.isSome != dataVal.isSome then
            addClause #[neg gp[a]![g]!, neg cl[a]![c]!]
          else if P.clauses[c]!.elim.isSome then
            -- 9b: an elimination clause has no head: nothing to match (9c: an induction clause only its goal)
            if let some (g0, _) := P.clauses[c]!.induct then
              if g != g0 then addClause #[neg gp[a]![g]!, neg cl[a]![c]!]
          else if P.goals[g]!.tgt.symKey != P.clauses[c]!.head.symKey then
            addClause #[neg gp[a]![g]!, neg cl[a]![c]!]
          else
            let r1 := S.root[(a, Side.goal, g)]!
            let r2 := S.root[(a, Side.clause, c)]!
            for i in [0:r1.size] do
              eqUnder #[gp[a]![g]!, cl[a]![c]!] (← lab r1[i]!) (← lab r2[i]!)
            -- 6.9: the built variable equals the value of the data clause at this node
            if let (some b, some _) := (dataGoal, dataVal) then
              eqUnder #[gp[a]![g]!, cl[a]![c]!] (← lab (slot a .goal b)) (← lab S.valueRoot[(a, c)]!)
    -- 6.5 decomposition
    setFamily "5 decomposition"
    let mut keys : Array (String × Nat) := #[]
    let mut bysym : Std.HashMap (String × Nat) (Array Obj) := {}
    let symOf : Obj → String × Nat
      | .rigid _ _ _ _ s _ | .trigid _ _ _ s _ | .value _ _ _ s _ => s
      | .ground t => t.symKey.get!
      | .slot .. => ("", 0)
    for o in S.rigid ++ S.trigid ++ S.groundApps do
      let s := symOf o
      unless bysym.contains s do keys := keys.push s
      bysym := bysym.insert s ((bysym.getD s #[]).push o)
    let mut npairs := 0
    let mut nexcl := 0
    -- R2: the at-most-one group of an activation literal: (goal side?, node, member)
    let mut group : Std.HashMap BLit (Bool × Nat × Nat) := {}
    if opts.exclusivePairs then
      for a in [0:N] do
        for g in [0:G] do
          unless dead gp[a]![g]! do group := group.insert gp[a]![g]! (true, a, g)
        for c in [0:C] do
          unless dead cl[a]![c]! do group := group.insert cl[a]![c]! (false, a, c)
    let exclusive := fun (o1 o2 : Obj) => match group.get? (actlit o1), group.get? (actlit o2) with
      | some (k1, a1, i1), some (k2, a2, i2) =>
        a1 == a2 && ((k1 == k2 && i1 != i2) || (opts.exclusiveMutant && k1 != k2))
      | _, _ => false
    for s in keys do
      let os := bysym[s]!
      for i in [0:os.size] do
        for j in [i+1:os.size] do
          let o1 := os[i]!
          let o2 := os[j]!
          if (o1 matches .ground _) && (o2 matches .ground _) then continue
          -- R2: never active together, so no clause (M8_PLAN 3.5)
          if opts.exclusivePairs && exclusive o1 o2 then nexcl := nexcl + 1; continue
          let l1 ← lab o1
          let l2 ← lab o2
          -- 6.10 pair pruning: templates that do not unify (variables renamed apart) never
          -- have equal values, so only require their labels to differ, in the idx field
          if opts.pairPruning then
            if let (some t1, some t2) := (tmplOf o1, tmplOf o2) then
              if !t1.unifiableApart t2 then
                let mut ds := #[]
                let mut differ := false
                for q in [L.SB:L.SB + L.IB] do
                  match l1[q]!, l2[q]! with
                  | .const x, .const z => if x != z then differ := true
                  | .const x, z => ds := ds.push (if x then neg z else z)
                  | x, .const z => ds := ds.push (if z then neg x else x)
                  | x, z =>
                    let d ← (newLit : CnfT μ _)
                    addClause #[neg d, x, z]; addClause #[neg d, neg x, neg z]; ds := ds.push d
                unless differ do addClause (#[neg (actlit o1), neg (actlit o2)] ++ ds)
                continue
          let mut ds := #[]
          let mut ok := true
          for q in [0:l1.size] do
            match l1[q]!, l2[q]! with
            | .const x, .const z => if x != z then ok := false; break
            | .const x, z => ds := ds.push (if x then neg z else z)
            | x, .const z => ds := ds.push (if z then neg x else x)
            | x, z =>
              let d ← (newLit : CnfT μ _)
              addClause #[neg d, x, z]; addClause #[neg d, neg x, neg z]; ds := ds.push d
          if !ok then continue
          npairs := npairs + 1
          let m ← (newLit : CnfT μ _)
          addClause (#[neg (actlit o1), neg (actlit o2)] ++ ds ++ #[m])
          let k1 := kids o1
          let k2 := kids o2
          for q in [0:k1.size] do eqUnder #[m] (← lab k1[q]!) (← lab k2[q]!)
    -- 6.6 links
    setFamily "6 links (environment copies)"
    for a in [0:N] do
      for b in [a+1:N] do
        for c in [0:C] do
          if dead cl[a]![c]! then continue
          -- every child: premises and data positions (a data child must see the variable
          -- it builds, 6.9)
          let cc := P.clauses[c]!
          for k in [0:cc.prems.size + cc.dataPos.size] do
            let child := if k < cc.prems.size then cc.prems[k]! else cc.dataPos[k - cc.prems.size]!.2
            -- 6.10 frame pruning: only the variables that occur below the child
            -- 9b-2: the resume premise of ¬tgt(g) reads what a resuming node of g reads (9b's resume links)
            if cc.resumes && k == 0 then
              if opts.contraLinkMutant then continue
              let gpos := P.goals[child]!
              for v in P.clauseFrame c do
                if opts.framePruning && !(belowG[child]!.contains v || gpos.eig.contains v ||
                    RE.any fun (j, g', _) => g' == child && belowJ[j]!.contains v) then continue
                eqUnder #[cl[a]![c]!, y a b k] (← lab (slot b .goal v)) (← lab (slot a .clause v))
              continue
            for v in P.clauseFrame c do
              if opts.framePruning && !(belowG[child]!.contains v) then continue
              eqUnder #[cl[a]![c]!, y a b k] (← lab (slot b .goal v)) (← lab (slot a .clause v))
    for b in [0:N] do
      for g in [0:b+1] do
        for c in [0:C] do
          if !P.clauses[c]!.isGlobal && !dead cl[b]![c]! then
            for v in P.clauses[c]!.env do
              -- 6.10 frame pruning: only the variables that occur in the clause
              if opts.framePruning && !(belowC[c]!.contains v) then continue
              eqUnder #[u b g, cl[b]![c]!] (← lab (slot b .clause v)) (← lab (slot g .goal v))
    -- 9b: the case links (fix 1: the copies of the elimination clause's frame) and the resume links
    if J > 0 then
      setFamily "13 cases (case and resume links)"
      for a in [0:N] do
        for b in [a+1:N] do
          for c in [0:C] do
            if dead cl[a]![c]! then continue
            let cc := P.clauses[c]!
            for i in [0:cc.cases.size] do
              let j := cc.cases[i]!
              let k := P.caseIndex c i
              for (v', v) in P.cases[j]!.frame do
                if opts.framePruning && !(belowJ[j]!.contains v') then continue
                eqUnder #[cl[a]![c]!, y a b k] (← lab (slot b .goal v')) (← lab (slot a .clause v))
      unless opts.resumeMutant do
        for a in [0:N] do
          for b in [a+1:N] do
            for g in [0:G] do
              if P.goals[g]!.dataVar.isSome || dead gp[a]![g]! then continue
              let gpos := P.goals[g]!
              for v in P.goalFrame g do
                -- eigenvariable slots are always linked: they are grounding candidates (6.5)
                if opts.framePruning && !(belowG[g]!.contains v || gpos.eig.contains v ||
                    RE.any fun (j, g', _) => g' == g && belowJ[j]!.contains v) then continue
                -- 9c: not at a re-entry child at v's binder (v is set to the case's term) or before it (v is
                -- fresh); the mutation checks keep the link at the binder, or after it
                let iv := if gpos.eig.contains v then some (eigIdx g v) else none
                let off : Array BLit := match iv with
                  | some i => RE.filterMap fun (j, g', b') =>
                    if g' != g || dead zc[b]![j]! then none
                    else
                      let ib := eigIdx g b'
                      if ib == i && opts.reentryLinkMutant then none
                      else if ib < i && opts.reentryFreshMutant then none
                      else if ib ≤ i then some (neg zc[b]![j]!) else none
                  | none => #[]
                eqUnder (#[rr a b, gp[a]![g]!] ++ off) (← lab (slot b .goal v)) (← lab (slot a .goal v))
    -- 9c (M9_PLAN 6.8, 6.9): re-entry. The substituted slot, the fresh eigenvariables after the binder, and sb
    if !RE.isEmpty then
      setFamily "14 induction (re-entry, substituted slots)"
      let eigsAll := P.eigs
      for a in [0:N] do
        for (j, g, b) in RE do
          if dead zc[a]![j]! then continue
          -- the binder's slot is the case's term
          unless opts.reentryLinkMutant do
            eqUnder #[zc[a]![j]!] (← lab (slot a .goal b)) (← lab S.caseRoot[(a, j)]!)
          -- the binders after it get fresh eigenvariables (the code an entering node gets)
          unless opts.reentryFreshMutant do
            let ib := eigIdx g b
            for h : i in [0:eigsAll.size] do
              let (g', v) := eigsAll[i]
              if g' != g || eigIdx g v ≤ ib then continue
              let code := 1 + a * (eigsAll.size + caseEigs.size) + i
              let cst := constBits 0 SB ++ constBits code IB ++ constBits 0 RB ++
                (Array.range N).map (fun x => BLit.const (x == a)) ++ L.openBits false
              eqUnder #[zc[a]![j]!] (← lab (slot a .goal v)) cst
      -- sb: set at a re-entry child at b, kept by a child that does not re-enter before b, and excluded by the rule
      for (g, b) in cands do
        let ib := eigIdx g b
        let atB := RE.filterMap fun (j, g', b') => if g' == g && b' == b then some j else none
        let before := RE.filterMap fun (j, g', b') => if g' == g && eigIdx g' b' < ib then some j else none
        for β in [0:N] do
          for j in atB do addClause #[neg zc[β]![j]!, sbl β g b]
          for α in [0:β] do
            addClause (#[neg (rr α β), neg (sbl α g b), sbl β g b] ++ before.map (zc[β]![·]!))
        unless opts.substMutant do
          for c in [0:C] do
            if P.clauses[c]!.induct == some (g, b) then
              for α in [0:N] do addClause #[neg cl[α]![c]!, neg (sbl α g b)]
        -- 9b-2 (the argument's addition, accepted in 6.13): sb along the resume edge of ¬tgt(g)'s premise. The child
        -- β of the contradiction rule carries α's sb, and the premise child π of ¬tgt(g) at δ (introducer β) gets it
        unless opts.contraSbMutant do
          for kc in [0:C] do
            if P.clauses[kc]!.contra != some g then continue
            let fg := P.clauses[kc]!.prems[0]!
            let hs := contraHyps.filter fun h => P.clauses[h]!.localOf == some fg
            for α in [0:N] do
              for β in [α+1:N] do
                addClause #[neg cl[α]![kc]!, neg (y α β 0), neg (sbl α g b), sbl β g b]
            for h in hs do
              for β in [0:N] do
                for δ in [β:N] do
                  for π in [δ+1:N] do
                    addClause #[neg cl[δ]![h]!, neg (u δ β), neg (y δ π 0), neg (sbl β g b), sbl π g b]
    -- 6.7 eigenvariables, occurs check, scope
    setFamily "7 eigenvariables, occurs check, scope"
    for a in [0:N] do
      for h : i in [0:eigs.size] do
        let (g, b) := eigs[i]
        if dead gp[a]![g]! then continue
        let code := 1 + a * (eigs.size + caseEigs.size) + i
        let cst := constBits 0 SB ++ constBits code IB ++ constBits 0 RB ++
          (Array.range N).map (fun x => BLit.const (x == a)) ++ L.openBits false
        -- 9b: only at a node that enters its position; a case child keeps its parent's values
        let cond := if resumeLits && !opts.eigUncondMutant then #[gp[a]![g]!, neg rs[a]!] else #[gp[a]![g]!]
        eqUnder cond (← lab (slot a .goal b)) cst
      -- 9b: the eigenvariable of a case position gets its case child's own code
      for h : i in [0:caseEigs.size] do
        let (j, b) := caseEigs[i]
        if dead zc[a]![j]! || opts.caseEigMutant then continue
        let code := 1 + a * (eigs.size + caseEigs.size) + eigs.size + i
        let cst := constBits 0 SB ++ constBits code IB ++ constBits 0 RB ++
          (Array.range N).map (fun x => BLit.const (x == a)) ++ L.openBits false
        eqUnder #[zc[a]![j]!] (← lab (slot a .goal b)) cst
    for o in S.rigid ++ S.trigid do
      let al := actlit o
      let lo ← lab o
      for ch in kids o do
        let lc ← lab ch
        if opts.occurs then ltUnder #[al] (L.rank lc) (L.rank lo)
        for g in [0:N] do addClause #[neg al, neg (L.esc lc)[g]!, (L.esc lo)[g]!]
    if opts.scope then
      for a in [0:N] do
        for c in [0:C] do
          if dead cl[a]![c]! then continue
          for b in P.clauses[c]!.vars do
            let E := L.esc (← lab (slot a .clause b))
            for g in [0:N] do
              if g > a then addClause #[neg cl[a]![c]!, neg E[g]!]
              else if g < a then addClause #[neg cl[a]![c]!, neg E[g]!, anc g a]
    -- 6.8 groundness and typing
    setFamily "8 groundness"
    let mut svMap : Std.HashMap (Nat × Nat × String) (Array (Obj × BLit × Bool)) := {}
    let mut ntyping := 0
    if opts.groundness then
      -- candidates (SPEC §6.8): non-open rigid objects of any node, ground objects, and
      -- eigenvariable goal slots, split by kind; type-template objects are never candidates
      let isLevelObj : Obj → Bool
        | .rigid _ _ _ _ (s, _) _ => s.startsWith Term.levelPrefix
        | .ground t => t.isLevel
        | _ => false
      let mut termCands : Array (Obj × BLit) := #[]
      let mut levelCands : Array (Obj × BLit) := #[]
      for o in S.rigid do
        if o matches .rigid _ _ _ _ _ true || o matches .value _ _ _ _ true then continue
        if isLevelObj o then levelCands := levelCands.push (o, actlit o)
        else termCands := termCands.push (o, actlit o)
      for t in groundList do
        if t.isLevel then levelCands := levelCands.push (.ground t, BLit.tt)
        else if t.isTermKind then termCands := termCands.push (.ground t, BLit.tt)
      for a in [0:N] do
        for (g, b) in eigs do
          unless dead gp[a]![g]! do termCands := termCands.push (slot a .goal b, gp[a]![g]!)
        for (j, b) in caseEigs do
          unless dead zc[a]![j]! do termCands := termCands.push (slot a .goal b, zc[a]![j]!)
      for a in [0:N] do
        for c in [0:C] do
          if dead cl[a]![c]! then continue
          for b in P.clauses[c]!.vars do
            let lv := isLevelVar b
            let tb := if lv then none else tyObj a (.var .clause b) .clause (varType b)
            let mut svs := #[]
            let mut kept := #[]
            for (o, al) in (if lv then levelCands else termCands) do
              let to := if lv then none else candTy o
              -- static decision when both types are closed
              let decided := match tb, to with
                | some (t1, _), some (t2, _) => t1.isGround && t2.isGround && opts.staticTyping
                | _, _ => false
              if decided then
                if let (some (t1, _), some (t2, _)) := (tb, to) then
                  if t1 != t2 then continue
              -- 6.10 candidate pruning: a candidate whose type cannot unify with the
              -- variable's type (variables renamed apart) can never be well typed
              if opts.candidatePruning && !decided then
                if let (some (t1, _), some (t2, _)) := (tb, to) then
                  if !t1.unifiableApart t2 then continue
              let sv ← (newLit : CnfT μ _)
              addClause #[neg sv, al]
              eqUnder #[sv] (← lab (slot a .clause b)) (← lab o)
              -- typing clause: sv ⇒ L(type of b at α) = L(type of o)
              let typed := lv || (tb.isSome && to.isSome)
              if typingOn && !decided then
                if let (some (_, ob), some (_, oo)) := (tb, to) then
                  eqUnder #[sv] (← lab ob) (← lab oo)
                  ntyping := ntyping + 1
              svs := svs.push sv
              kept := kept.push (o, sv, typed)
            addClause (#[neg cl[a]![c]!] ++ svs)
            svMap := svMap.insert (a, c, b) kept
    return (npairs, ntyping, svMap, nexcl)
  let (((pairs, ntyping, svMap, nexcl), ls), F) ← (families.run {}).run F0
  return { cnf := F, vars := V, sv := svMap, labels := ls.labels, allocs := ls.allocs,
           info := { W, SB, IB, RB, pairs, rigid := S.rigid.size, ground := groundList.size,
                     typeRigid := S.trigid.size, typing := ntyping, exclusiveSkipped := nexcl,
                     rootSize := NB.bind (·.s[0]?.join),
                     gpDead := gp.foldl (fun n r => n + (r.filter dead).size) 0,
                     clDead := cl.foldl (fun n r => n + (r.filter dead).size) 0 } }

/-- Encode the forest with node bound `N` (SPEC §6.1 to 6.8; enc.py `encode`). -/
def encode (P : Forest) (N : Nat) (opts : EncodeOptions := {}) : Encoding := Id.run (encodeT P N opts)

/-- 10d-fix (M10_PLAN 7.5, decision 3.2): `encode`, stopped when `chk` says so (`none`); the same CNF otherwise. -/
def encodeStop (P : Forest) (N : Nat) (opts : EncodeOptions) (chk : BaseIO Bool) : BaseIO (Option Encoding) :=
  StopIO.run' (encodeT P N opts) chk

/-! ## Reading the proof skeleton from a model (SPEC §8 step 1) -/

structure SkelNode where
  node : Nat
  goal : Nat
  clause : Nat
  /-- The child node proving each premise, in premise order. -/
  children : Array Nat
  /-- For a local clause, the node that introduced it. -/
  intro : Option Nat
  /-- For each data position of the clause, the child node that builds it, if any. -/
  dataChildren : Array (Option Nat) := #[]
  /-- 9b: for an elimination clause, the case child of each case, in case order. -/
  caseChildren : Array Nat := #[]
  deriving Repr, Inhabited

/-- Read the tree from the structural variables. Fails if the model does not describe a
tree rooted at node 0; that would be an encoder bug. -/
def readSkeleton (P : Forest) (V : Vars) (m : Array Bool) : Except String (Array SkelNode) := do
  let val := BLit.eval m
  let mut out := #[]
  for a in [0:V.N] do
    unless val V.act[a]! do break
    let some c := (List.range P.clauses.size).find? (fun c => val V.cl[a]![c]!)
      | throw s!"active node {a} applies no clause"
    let some g := (List.range P.goals.size).find? (fun g => val V.gp[a]![g]!)
      | throw s!"active node {a} solves no goal position"
    let mut kids := #[]
    for k in [0:P.clauses[c]!.prems.size] do
      let some b := (List.range' (a+1) (V.N-(a+1))).find? (fun b => val V.y[(a, b, k)]!)
        | throw s!"node {a} has no child for premise {k}"
      kids := kids.push b
    let np := P.clauses[c]!.prems.size
    let mut dkids := #[]
    for j in [0:P.clauses[c]!.dataPos.size] do
      dkids := dkids.push ((List.range' (a+1) (V.N-(a+1))).find? (fun b => val V.y[(a, b, np + j)]!))
    let mut ckids := #[]
    for i in [0:P.clauses[c]!.cases.size] do
      let k := P.caseIndex c i
      let some b := (List.range' (a+1) (V.N-(a+1))).find? (fun b => val V.y[(a, b, k)]!)
        | throw s!"node {a} has no child for case {i}"
      ckids := ckids.push b
    let intro := (List.range (a+1)).find? (fun γ => val V.u[(a, γ)]!)
    out := out.push { node := a, goal := g, clause := c, children := kids, intro, dataChildren := dkids,
                      caseChildren := ckids }
  return out

/-- Render a skeleton like the prototype's `term`: `fun eigs hyps => name(children)`. -/
partial def renderSkeleton (P : Forest) (sk : Array SkelNode) (a : Nat) (resumed : Bool := false) : String :=
  let n := sk[a]!
  let c := P.clauses[n.clause]!
  let g := P.goals[n.goal]!
  let dkids := (c.dataPos.zip n.dataChildren).filterMap fun ((b, _), β?) =>
    β?.map fun β => (b.splitOn "#").head! ++ ":=" ++ renderSkeleton P sk β
  -- 9b: a case child introduces its case position's eigenvariable and hypotheses, not g's binders
  let ckids := (c.cases.zip n.caseChildren).map fun (j, β) =>
    let cp := P.cases[j]!
    let bs := cp.eig ++ (cp.hyps.filter (P.clauses[·]!.elim.isNone)).map (P.clauses[·]!.name)
    (if bs.isEmpty then "" else "fun " ++ " ".intercalate bs.toList ++ " => ") ++ renderSkeleton P sk β (resumed := true)
  let kids := n.children.map (renderSkeleton P sk) ++ dkids ++ ckids
  let s := c.name ++ (if kids.isEmpty then "" else "(" ++ ", ".intercalate kids.toList ++ ")")
  let bs := if resumed then #[] else g.eig ++ g.hyps.map (P.clauses[·]!.name)
  (if bs.isEmpty then "" else "fun " ++ " ".intercalate bs.toList ++ " => ") ++ s

end SolveBySat
