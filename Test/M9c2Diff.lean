/-
Milestone 9c-2 (M9_PLAN 6.10): differential tests on forests with listed principles and proof fields.

Random forests whose root has data binders of three tags get, from `addRules` below (pure, the structure the compiler
makes from Lean principles), one induction clause per rule on each tagged binder, its re-entry positions, its case
hypotheses and its induction hypotheses:
- `N`, a `Nat`-like type: 9c's default rule (`z`; `s(f)` with a hypothesis at `f`) and, each present in a forest with
  probability 3/4, three listed principles:
  - `strong` (as `Nat.strongRecOn`): one case whose term is the bare field `f`, and the hypothesis
    `∀ z, lt(z, f) → goal[b := z]` (a clause variable and a premise `Qᵢ`);
  - `two` (as a two-step induction): cases `z`, `s(z)`, `s(s(f))`, hypotheses at `f` and `s(f)`;
  - `pos` (as `NatInd.posInd`): cases `z` and the bare field `f`, with the case hypothesis `pos(f)` (a premise without
    the motive) and the hypothesis at `pr(f)`;
- `F(rN)`, a `Fin`-like type with the parameter `rN` (a root binder before it): case analysis, one case
  `fmk(rN, f, ⋆)` with the case hypothesis `lt(f, rN)` from its proof field;
- `PR`, a pair with a proof field: one case `pmk(f, g, ⋆)` with the case hypothesis `le(f, g)`.

The root's own binders interleave data binders and hypotheses. With probability 3/4, H gets clauses that make the target
provable by one rule on one binder: per case, the head is the target at the case term, with premises for its case
hypotheses and its induction hypotheses (for `strong`, a premise goal with its own binder and hypothesis `lt`). The
encoder (groundness off, as in the earlier differentials) is compared with `Reference` (9c's, with its substituted-slot
rule explicit) at every N from 1 to 5: 0 mismatches.

Mutation checks (6.10), on mutated forests against the reference on the forest as made; each must give mismatches:
- `ihPrem`: the listed principles' induction hypotheses without their premises `Qᵢ`;
- `dropField`: the case hypotheses from proof fields left out (this must lose proofs: counted separately);
- `wrongField`: each case hypothesis with its fields rotated by one (`le(g, f)`);
- `params`: the parameter of `F`'s case term and case hypothesis not unified with the binder's type (`s(rN)` for `rN`).

Usage: `test_m9c2diff [seeds] [workers]`. Exit 0 iff every check passes.
-/
import SolveBySat
import Test.Util

open SolveBySat

namespace M9c2Diff

abbrev Tags := Std.HashMap String String

structure G where
  k : Nat := 0
  tags : Tags := {}

abbrev GM := StateT G RM

def fresh (p : String) : GM String := modifyGet fun s => (s!"{p}{s.k + 1}", { s with k := s.k + 1 })

def C (s : String) (as : Array Term := #[]) : Term := .app s!"c:{s}" as

def star : Term := Term.const Term.proofSym

/-- One case of a rule: its fields (placeholders), its term, its case hypotheses and its induction hypotheses
(clause variables, premises, term), over the fields, the placeholders `z…` and the parameter `rN`. -/
structure CaseSpec where
  fields : Array String
  term : Term
  hyps : Array Term := #[]
  ihs : Array (Array String × Array Term × Term) := #[]
  deriving Inhabited

structure RuleSpec where
  name : String
  cases : Array CaseSpec
  listed : Bool := false
  proofFields : Bool := false
  deriving Inhabited

def listedNames : Array String := #["strong", "two", "pos"]

/-- The rules of a tag; `listed` are the listed principles present in the forest; `paramMut` puts `s(rN)` for the
parameter `rN` (the mutation `params`). -/
def ruleSpecs (tag : String) (listed : Array String) (paramMut : Bool := false) : Array RuleSpec :=
  let f0 := Term.var "f0"
  let f1 := Term.var "f1"
  let z0 := Term.var "z0"
  let rN : Term := if paramMut then C "s" #[.var "rN"] else .var "rN"
  match tag with
  | "N" =>
    #[{ name := "Nrec", cases := #[{ fields := #[], term := C "z" },
                                   { fields := #["f0"], term := C "s" #[f0], ihs := #[(#[], #[], f0)] }] }] ++
    listed.filterMap fun p => match p with
      | "strong" => some { name := "strong", listed := true,
                           cases := #[{ fields := #["f0"], term := f0, ihs := #[(#["z0"], #[C "lt" #[z0, f0]], z0)] }] }
      | "two" => some { name := "two", listed := true,
                        cases := #[{ fields := #[], term := C "z" }, { fields := #[], term := C "s" #[C "z"] },
                                   { fields := #["f0"], term := C "s" #[C "s" #[f0]],
                                     ihs := #[(#[], #[], f0), (#[], #[], C "s" #[f0])] }] }
      | "pos" => some { name := "pos", listed := true,
                        cases := #[{ fields := #[], term := C "z" },
                                   { fields := #["f0"], term := f0, hyps := #[C "pos" #[f0]],
                                     ihs := #[(#[], #[], C "pr" #[f0])] }] }
      | _ => none
  | "F" => #[{ name := "Fcases", proofFields := true,
               cases := #[{ fields := #["f0"], term := C "fmk" #[rN, f0, star], hyps := #[C "lt" #[f0, rN]] }] }]
  | "PR" => #[{ name := "PRcases", proofFields := true,
                cases := #[{ fields := #["f0", "f1"], term := C "pmk" #[f0, f1, star], hyps := #[C "le" #[f0, f1]] }] }]
  | _ => #[]

/-- A data term of tag `t` over the variables `vs` (by tag). -/
partial def rndData (t : String) (vs : Std.HashMap String (Array Term)) (d : Nat := 0) (pv : Nat := 450) :
    RM Term := do
  let mine := (vs.get? t).getD #[]
  let r ← rnd 0 999
  if !mine.isEmpty && r < pv then return ← choice mine
  match t with
  | "N" => if r < 750 || d ≥ 1 then return C "z" else return C "s" #[← rndData "N" vs (d + 1) pv]
  | "F" => return C "fmk" #[← rndData "N" vs 1 900, C "z", star]
  | _ => return C "pmk" #[C "z", C "z", star]

/-- An atom: a predicate on one or two data terms. -/
def rndAtom (vs : Std.HashMap String (Array Term)) (pv : Nat := 450) : RM Term := do
  match ← rnd 0 6 with
  | 0 => return C "P" #[← rndData "N" vs 0 pv]
  | 1 => return C "Q" #[← rndData "N" vs 0 pv, ← rndData "N" vs 0 pv]
  | 2 => return C "U" #[← rndData "F" vs 0 pv]
  | 3 => return C "W" #[(((vs.get? "N").getD #[]).find? (· == .var "rN")).getD (C "z"), ← rndData "F" vs 0 pv]
  | 4 => return C "V" #[← rndData "PR" vs 0 pv]
  | 5 => return C "X" #[← rndData "PR" vs 0 pv, ← rndData "N" vs 0 pv]
  | _ => return C "P" #[← rndData "N" vs 0 pv]

def addVar (vs : Std.HashMap String (Array Term)) (t v : String) : Std.HashMap String (Array Term) :=
  vs.insert t (((vs.get? t).getD #[]).push (.var v))

/-- A random clause of H: 0 to 2 variables (tagged), 0 to 2 premises (plain atoms). -/
def rndClause : GM ClauseT := do
  let mut vs : Array String := #[]
  let mut sc : Std.HashMap String (Array Term) := {}
  for _ in [0:← (choice #[0, 1, 1, 2] : RM Nat)] do
    let t ← (choice #["N", "N", "F", "PR"] : RM String)
    let v ← fresh "v"
    vs := vs.push v
    sc := addVar sc t v
  let mut prems := #[]
  for _ in [0:← (choice #[0, 1, 1, 2] : RM Nat)] do prems := prems.push (GoalT.mk (← (rndAtom sc : RM Term)) [] [])
  return .mk s!"c{← fresh ""}" (← (rndAtom sc : RM Term)) vs.toList prems.toList

/-- Clauses of H that prove the target `tgt` by one rule on one binder the target mentions (a listed principle with
probability 3/4 when one is present for its tag): per case, the head is the target with the binder at the case term (the
fields and the other root binders are clause variables); the premises are its case hypotheses (probability 4/5 each) and
its induction hypotheses (13/20 each, 9/10 for one with clause variables): the target at the hypothesis's
term, with a binder after `b` at a fresh variable with probability 1/4; for a hypothesis with clause variables (`strong`),
a premise goal with its own binder and the premises `Qᵢ` as its hypotheses. -/
def seed (tgt : Term) (eigs data : Array String) (listed : Array String) : GM (Array ClauseT) := do
  let inTgt := data.filter (Term.varsOf tgt).contains
  if inTgt.isEmpty then return #[]
  let b ← (choice inTgt : RM String)
  let ib := eigs.idxOf b
  let tag := (← get).tags.getD b "N"
  -- a listed principle with probability 3/4 when one is present for the tag
  let rs := ruleSpecs tag listed
  let ls := rs.filter (·.listed)
  let R ← if !ls.isEmpty && (← (chance 750 : RM Bool)) then (choice ls : RM RuleSpec) else (choice rs : RM RuleSpec)
  let mut out := #[]
  for cs in R.cases do
    let k ← fresh "_"
    let mut gen : Std.HashMap String Term := {}
    for e in eigs do
      unless e == b do gen := gen.insert e (.var s!"g{e}{k}")
    let fmap : Std.HashMap String Term := cs.fields.foldl (fun m f => m.insert f (.var s!"v{f}{k}")) {}
    let sub := fun (t : Term) => t.subst fun v => (fmap.get? v).orElse fun _ => if v == "rN" then gen.get? "rN" else none
    let head := tgt.subst fun v => if v == b then some (sub cs.term) else gen.get? v
    let mut prems : Array GoalT := #[]
    let mut own : Std.HashSet String := {}
    for h in cs.hyps do
      if ← (chance 800 : RM Bool) then prems := prems.push (.mk (sub h) [] [])
    for (zs, qs, t) in cs.ihs do
      -- a hypothesis with clause variables (`strong`) with probability 9/10, the others 13/20
      unless ← (chance (if zs.isEmpty then 650 else 900) : RM Bool) do continue
      let mut zmap : Std.HashMap String Term := {}
      let mut zs' := #[]
      for z in zs do
        let m ← fresh "m"
        zmap := zmap.insert z (.var m)
        zs' := zs'.push m
        own := own.insert m
      let subZ := fun (u : Term) => (sub u).subst (zmap.get? ·)
      let mut m := gen.insert b (subZ t)
      for e in eigs do
        if eigs.idxOf e > ib && (← (chance 250 : RM Bool)) then m := m.insert e (.var (← fresh "q"))
      let hq ← qs.mapM fun q => do return ClauseT.mk s!"hq{← fresh ""}" (subZ q) [] []
      prems := prems.push (.mk (tgt.subst (m.get? ·)) zs'.toList hq.toList)
    -- the clause variables: every variable of the head and the premises but the premise goals' own binders
    let premVars := prems.foldl (fun acc (p : GoalT) => match p with
      | .mk t _ hs => hs.foldl (fun a (c : ClauseT) => match c with | .mk _ h _ _ => a.insertMany (Term.varsOf h))
          (acc.insertMany (Term.varsOf t))) ({} : Std.HashSet String)
    let occ := (premVars.insertMany (Term.varsOf head)).toArray.filter (!own.contains ·)
    out := out.push (.mk s!"s{k}" head (Forest.sortStrs occ).toList prems.toList)
  return out

/-- A random forest: the root binds `rN` (an `N`, the parameter of `F`), then 1 or 2 data binders (2 with probability
1/4) of random tags with 0 to 2 hypotheses among them, and has 1 to 3 random clauses of H; the listed principles present
(each with probability 3/4). -/
def rndProblem : RM (Forest × Tags × Array String) := do
  let go : GM (Forest × Array String) := do
    let mut listed := #[]
    for p in listedNames do
      if ← (chance 750 : RM Bool) then listed := listed.push p
    let mut eigs : Array String := #["rN"]
    let mut binders : Array (Bool × Nat) := #[(true, 0)]
    let mut sc : Std.HashMap String (Array Term) := addVar {} "N" "rN"
    let mut hyps : Array ClauseT := #[]
    let nd ← (choice #[1, 1, 1, 2] : RM Nat)
    let nh ← (rnd 0 2 : RM Nat)
    let mut slots : Array Nat := #[]
    for _ in [0:nh] do slots := slots.push (← (rnd 1 nd : RM Nat))
    for i in [1:nd+1] do
      let t ← (choice #["N", "N", "N", "F", "PR"] : RM String)
      let e ← fresh "r"
      eigs := eigs.push e
      binders := binders.push (true, eigs.size - 1)
      sc := addVar sc t e
      modify fun s => { s with tags := s.tags.insert e t }
      for sl in slots do
        if sl == i then
          hyps := hyps.push (.mk s!"h{← fresh ""}" (← (rndAtom sc : RM Term)) [] [])
          binders := binders.push (false, hyps.size - 1)
    let dataVs := eigs.extract 1 eigs.size
    let nOf := fun (t : Term) => (dataVs.filter (Term.varsOf t).contains).size
    let mut draws : Array Term := #[]
    for _ in [0:20] do draws := draws.push (← (rndAtom sc 900 : RM Term))
    let tgt := (draws.find? (nOf · ≥ 2)).getD ((draws.find? (nOf · ≥ 1)).getD draws.back!)
    let root : GoalT := .mk tgt eigs.toList hyps.toList
    let mut cs := #[]
    for _ in [0:← (rnd 1 3 : RM Nat)] do cs := cs.push (← rndClause)
    if ← (chance 750 : RM Bool) then cs := cs ++ (← seed tgt eigs dataVs listed)
    match Forest.build root cs.toList with
    | .error e => panic! s!"generator: {e}"
    | .ok F =>
      let mut eigPos := Array.replicate eigs.size 0
      let mut F := F
      for h : p in [0:binders.size] do
        let (isData, k) := binders[p]
        if isData then eigPos := eigPos.set! k p
        else
          let c := F.goals[0]!.hyps[k]!
          F := { F with clauses := F.clauses.modify c fun cl => { cl with hypPos := some p } }
      pure ({ F with goals := F.goals.modify 0 fun g => { g with eigPos } }, listed)
  let ((F, listed), s) ← go.run {}
  return (F, s.tags, listed)

/-- The mutations of 6.10 (none: the forest as the compiler makes it). -/
structure Mut where
  ihPrem : Bool := false
  dropField : Bool := false
  wrongField : Bool := false
  params : Bool := false

/-- Add, for each tagged binder of the root, its rules: an induction clause, one re-entry position per case (fields
fresh), its case hypotheses (clauses local to the position, Env the values before the binder and the fields) and its
induction hypotheses (head the target with the binder at the hypothesis's term and the binders after it at fresh clause
variables; variables its own and those; premises its `Qᵢ` and the hypotheses after the binder). -/
def addRules (F : Forest) (tags : Tags) (listed : Array String) (mu : Mut := {}) : Forest := Id.run do
  let mut F := F
  let mut k := 0
  let g := 0
  let gp := F.goals[g]!
  for b in gp.eig do
    let some tag := tags.get? b | continue
    let ib := F.eigIndex g b
    let before := gp.eig.filter (F.eigIndex g · < ib)
    let after := gp.eig.filter (F.eigIndex g · > ib)
    let afterHyps := gp.hyps.filter fun h => match F.clauses[h]!.hypPos with
      | some p => p > ib
      | none => false
    let renv := Forest.sortStrs (gp.env ++ before)
    for R in ruleSpecs tag listed mu.params do
      let cid := F.clauses.size
      F := { F with clauses := F.clauses.push { name := s!"ind.{R.name}.{b}", head := .app "elim:induct" #[], vars := #[],
                                                 prems := #[], env := #[], localOf := none, elim := some .induct,
                                                 induct := some (g, b) } }
      let mut js := #[]
      for h : i in [0:R.cases.size] do
        let cs := R.cases[i]
        k := k + 1
        let fields := cs.fields.map (s!"{·}_{R.name}{k}")
        let fmap : Std.HashMap String Term :=
          (cs.fields.zip fields).foldl (fun m (p, f) => m.insert p (.var f)) {}
        -- the mutation `wrongField`: the fields rotated by one in the case hypotheses
        let rot : Std.HashMap String Term := if mu.wrongField && fields.size > 1 then
          (Array.range fields.size).foldl (fun m q => m.insert cs.fields[q]! (.var fields[(q + 1) % fields.size]!)) {}
          else fmap
        let term := cs.term.subst (fmap.get? ·)
        let j := F.cases.size
        F := { F with cases := F.cases.push { elim := cid, idx := i, eig := fields,
                                              reentry := some { goal := g, binder := b, term, renv } } }
        let env := Forest.sortStrs (renv ++ fields)
        let mut hs := #[]
        unless mu.dropField && R.proofFields do
          for h' in cs.hyps do
            let c := F.clauses.size
            F := { F with clauses := F.clauses.push { name := s!"hyp.{R.name}.{b}.{i}", head := h'.subst (rot.get? ·),
                                                       vars := #[], prems := #[], env, localOf := none, caseOf := some j } }
            hs := hs.push c
        for h' : q in [0:cs.ihs.size] do
          let (zs, qs, t) := cs.ihs[q]
          let zv := zs.map (s!"{·}_ih{k}_{q}")
          let zmap : Std.HashMap String Term := (zs.zip zv).foldl (fun m (z, v) => m.insert z (.var v)) fmap
          let av := after.map (· ++ s!"_ih{k}_{q}")
          let vars := zv ++ av
          let ren := fun (v : String) =>
            if v == b then some (t.subst (zmap.get? ·))
            else match after.idxOf? v with
              | some m => some (.var av[m]!)
              | none => none
          let mut prems := #[]
          unless mu.ihPrem && R.listed do
            for qq in qs do
              let gid := F.goals.size
              F := { F with goals := F.goals.push { tgt := qq.subst (zmap.get? ·), eig := #[], hyps := #[],
                                                    env := Forest.sortStrs (env ++ vars) } }
              prems := prems.push gid
          for hh in afterHyps do
            let gid := F.goals.size
            F := { F with goals := F.goals.push { tgt := F.clauses[hh]!.head.subst ren, eig := #[], hyps := #[],
                                                  env := Forest.sortStrs (env ++ vars) } }
            prems := prems.push gid
          let c := F.clauses.size
          F := { F with clauses := F.clauses.push { name := s!"ih.{R.name}.{b}.{i}.{q}", head := gp.tgt.subst ren, vars,
                                                     prems, env, localOf := none, caseOf := some j } }
          hs := hs.push c
        F := { F with cases := F.cases.modify j fun cp => { cp with hyps := hs } }
        js := js.push j
      F := { F with clauses := F.clauses.modify cid fun c => { c with cases := js } }
  return F

def problemOf (seed : Nat) (mu : Mut := {}) : Forest :=
  let (F, tags, listed) := (rndProblem.run ⟨seed.toUInt64 * 2654435761 + 90502⟩).1
  addRules F tags listed mu

def solve (P : Forest) (N : Nat) : IO (Option (Array SkelNode)) := do
  let E := encode P N { groundness := false }
  if E.info.earlyExit then return none
  match ← runSolver E.cnf with
  | .unsat => return none
  | .sat m =>
    match readSkeleton P E.vars m with
    | .ok sk => return some sk
    | .error e => throw <| IO.userError s!"bad skeleton: {e}"

structure Stats where
  forests : Nat := 0
  withRules : Nat := 0
  total : Nat := 0
  provable : Nat := 0
  /-- Proofs that use a rule node, by rule: Nrec, strong, two, pos, Fcases, PRcases. -/
  byRule : Array Nat := #[0, 0, 0, 0, 0, 0]
  usesListed : Nat := 0
  /-- Proofs that use a case hypothesis, from a principle's premise (pos) or from a proof field. -/
  usesMinorHyp : Nat := 0
  usesFieldHyp : Nat := 0
  /-- Proofs that use an induction hypothesis with a premise (`strong`). -/
  usesIHPrem : Nat := 0
  mismatches : Array (Nat × Nat × Bool × Bool) := #[]
  /-- Mutation mismatches: ihPrem, dropField, wrongField, params; and the proofs dropField loses. -/
  muts : Array Nat := #[0, 0, 0, 0]
  lost : Nat := 0
  boundsViolations : Nat := 0
  errors : Array String := #[]

def Stats.add (a b : Stats) : Stats :=
  { forests := a.forests + b.forests, withRules := a.withRules + b.withRules, total := a.total + b.total,
    provable := a.provable + b.provable, byRule := (a.byRule.zip b.byRule).map (fun (x, y) => x + y),
    usesListed := a.usesListed + b.usesListed, usesMinorHyp := a.usesMinorHyp + b.usesMinorHyp,
    usesFieldHyp := a.usesFieldHyp + b.usesFieldHyp, usesIHPrem := a.usesIHPrem + b.usesIHPrem,
    mismatches := a.mismatches ++ b.mismatches, muts := (a.muts.zip b.muts).map (fun (x, y) => x + y),
    lost := a.lost + b.lost, boundsViolations := a.boundsViolations + b.boundsViolations, errors := a.errors ++ b.errors }

def ruleNames : Array String := #["Nrec", "strong", "two", "pos", "Fcases", "PRcases"]

def chunk (seeds : List Nat) (maxN : Nat) : IO Stats := do
  let mut st : Stats := {}
  for seed in seeds do
    let P := problemOf seed
    let muts : Array Mut := #[{ ihPrem := true }, { dropField := true }, { wrongField := true }, { params := true }]
    let PMs := muts.map (problemOf seed ·)
    let mut bad := none
    for Q in #[P] ++ PMs do
      if let .error e := Q.check then bad := some e
    if let some e := bad then st := { st with errors := st.errors.push s!"seed {seed}: {e}" }; continue
    st := { st with forests := st.forests + 1, withRules := st.withRules + (if P.reentries.isEmpty then 0 else 1) }
    let B := NodeBounds.compute P
    for N in [1:maxN+1] do
      let r := Reference.provable P N
      let s ← solve P N
      st := { st with total := st.total + 1, provable := st.provable + (if r then 1 else 0) }
      if s.isSome != r then st := { st with mismatches := st.mismatches.push (seed, N, r, s.isSome) }
      if let some sk := s then
        let names := sk.map (P.clauses[·.clause]!.name)
        for h : q in [0:ruleNames.size] do
          if names.any (·.startsWith s!"ind.{ruleNames[q]}.") then st := { st with byRule := st.byRule.modify q (· + 1) }
        if names.any fun n => n.startsWith "ind.strong." || n.startsWith "ind.two." || n.startsWith "ind.pos." then
          st := { st with usesListed := st.usesListed + 1 }
        if names.any (·.startsWith "hyp.pos.") then st := { st with usesMinorHyp := st.usesMinorHyp + 1 }
        if names.any fun n => n.startsWith "hyp.Fcases." || n.startsWith "hyp.PRcases." then
          st := { st with usesFieldHyp := st.usesFieldHyp + 1 }
        if names.any (·.startsWith "ih.strong.") then st := { st with usesIHPrem := st.usesIHPrem + 1 }
        for n in sk do
          unless B.gpLive N n.node n.goal && B.clLive N n.node n.clause do
            st := { st with boundsViolations := st.boundsViolations + 1 }
          for (j, β) in P.clauses[n.clause]!.cases.zip n.caseChildren do
            unless B.zcLive β j do st := { st with boundsViolations := st.boundsViolations + 1 }
      unless P.reentries.isEmpty do
        for h : q in [0:PMs.size] do
          let sm ← solve PMs[q] N
          if sm.isSome != r then st := { st with muts := st.muts.modify q (· + 1) }
          if q == 1 && r && sm.isNone then st := { st with lost := st.lost + 1 }
  return st

def run (seeds maxN workers : Nat) : IO Stats := do
  let chunks := (List.range workers).map fun w => (List.range seeds).filter (· % workers == w)
  let tasks ← chunks.mapM fun ch => IO.asTask (chunk ch maxN) .dedicated
  let mut out : Stats := {}
  for tk in tasks do
    match ← IO.wait tk with
    | .error e => throw e
    | .ok s => out := out.add s
  return out

end M9c2Diff

open M9c2Diff in
def main (args : List String) : IO UInt32 := do
  let seeds := (args[0]? >>= String.toNat?).getD 600
  let workers := (args[1]? >>= String.toNat?).getD 4
  IO.println s!"solver: {← findSolver}"
  let t0 ← IO.monoMsNow
  let d ← run seeds 5 workers
  for e in d.errors do IO.println s!"ERROR {e}"
  for (s, N, r, x) in d.mismatches do IO.println s!"MISMATCH seed {s} N {N} ref {r} sat {x}"
  let byS := ", ".intercalate ((ruleNames.zip d.byRule).toList.map fun (n, k) => s!"{n} {k}")
  IO.println s!"differential with listed principles and proof fields: {d.forests} forests ({d.withRules} with rules), \
    {d.total} comparisons, {d.provable} provable; proofs using a rule: {byS}; {d.usesListed} use a listed principle, \
    {d.usesMinorHyp} a principle's case hypothesis, {d.usesFieldHyp} a proof field's, {d.usesIHPrem} an induction \
    hypothesis with a premise; {d.mismatches.size} mismatches [{((← IO.monoMsNow) - t0) / 1000}s]"
  let okD := d.errors.isEmpty && d.mismatches.isEmpty && d.total ≥ 2500 && d.usesListed ≥ 100 &&
    d.usesMinorHyp ≥ 20 && d.usesFieldHyp ≥ 50 && d.usesIHPrem ≥ 30
  IO.println s!"{if okD then "PASS" else "FAIL"} differential with listed principles and proof fields (need ≥ 2500 \
    comparisons, ≥ 100 proofs using a listed principle, ≥ 20 a principle's case hypothesis, ≥ 50 a proof field's, \
    ≥ 30 an induction hypothesis with a premise, 0 mismatches)"
  let okB := d.boundsViolations == 0
  IO.println s!"{if okB then "PASS" else "FAIL"} node bounds on models: {d.boundsViolations} violations"
  let names := #["induction hypothesis without its premises", "case hypotheses from proof fields dropped",
                 "case hypothesis with the wrong field", "parameters not unified with the binder's type"]
  let mut okM := true
  for h : i in [0:names.size] do
    let k := d.muts[i]!
    IO.println s!"{if k > 0 then "PASS" else "FAIL"} mutation {names[i]}: {k} mismatches"
    okM := okM && k > 0
  let okL := d.lost > 0
  IO.println s!"{if okL then "PASS" else "FAIL"} mutation case hypotheses from proof fields dropped loses proofs: {d.lost}"
  return if okD && okB && okM && okL then 0 else 1
