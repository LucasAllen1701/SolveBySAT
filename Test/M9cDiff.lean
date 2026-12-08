/-
Milestone 9c (M9_PLAN 6.8, amendment 6.9): differential tests on forests with induction clauses.

Random forests whose goal positions have data binders of three small inductive types get their induction
clauses, re-entry positions and induction hypotheses from `addInduct` below (pure, the same structure the
compiler makes from Lean eliminators):
- `N`, a `Nat`-like type: cases `z` and `s(f)`, one hypothesis on `f` (structural induction);
- `L(rT)`, a `List`-like type with the parameter `rT` (a root binder before it): cases `nil(rT)` and
  `cons(rT, h, t)`, one hypothesis on `t`;
- `B`, a type with two constant constructors `tt`, `ff` and no recursive field: case analysis, no hypothesis.

The root's own binders interleave data binders and hypotheses (`eigPos`, `hypPos`), so a hypothesis can lie
before or after a candidate binder. The encoder (groundness off, as in the earlier differentials) is compared with
`Reference` (extended with the rules at the level of the proof class) at every N from 1 to 5: 0 mismatches.
Reported: the comparisons whose proof uses each rule, and those whose proof nests two.

Mutation checks (6.8), on the same forests; each must give mismatches, or for `subst` a model the decoder rejects:
- `link`: a re-entry child's binder slot linked to the parent's instead of set to the case's term;
- `ih`: each induction hypothesis states the goal at the binder itself, not at its field (a mutated forest);
- `fresh`: a re-entry child's binders after the binder keep the parent's values;
- `subst`: a rule may apply where its binder's slot holds a substituted term. The proofs found are the same
  (such a rule only adds a case), so the differential cannot see it; instead a CNF that also requires a rule
  at a re-entry child of the same binder must be satisfiable with the mutation and unsatisfiable without it (the
  decoder rejects such a model: the major premise is not a variable).

Usage: `test_m9cdiff [seeds] [workers]`. Exit 0 iff every check passes.
-/
import SolveBySat
import Test.Util

open SolveBySat

namespace M9cDiff

/-- The type of a data binder, by tag: `N`, `L` or `B`. -/
abbrev Tags := Std.HashMap String String

structure G where
  k : Nat := 0
  tags : Tags := {}

abbrev GM := StateT G RM

def fresh (p : String) : GM String := modifyGet fun s => (s!"{p}{s.k + 1}", { s with k := s.k + 1 })

def C (s : String) (as : Array Term := #[]) : Term := .app s!"c:{s}" as

/-- A data term of tag `t` over the variables `vs` of that tag (depth at most 1); `ty` is `L`'s parameter. -/
partial def rndData (t : String) (vs : Array Term) (ty : Term) (d : Nat := 0) (pv : Nat := 450) : RM Term := do
  let r ← rnd 0 999
  if !vs.isEmpty && r < pv then return ← choice vs
  match t with
  | "N" => if r < 750 || d ≥ 1 then return C "z" else return C "s" #[← rndData t vs ty (d + 1) pv]
  | "L" => if r < 750 || d ≥ 1 then return C "nil" #[ty] else
      return C "cons" #[ty, C "a", ← rndData t vs ty (d + 1) pv]
  | _ => return C (← choice #["tt", "ff"])

/-- An atom: a unary predicate on one data term, or a binary one on two (its tags fixed by the name). -/
def rndAtom (vs : Std.HashMap String (Array Term)) (pv : Nat := 450) : RM Term := do
  let get := fun t => (vs.get? t).getD #[]
  -- the type parameter of `L`: the root's `rT`, or a clause's own type variable
  let ty := (get "T")[0]?.getD (C "A")
  match ← rnd 0 5 with
  | 0 => return C "P" #[← rndData "N" (get "N") ty 0 pv]
  | 1 => return C "Q" #[← rndData "N" (get "N") ty 0 pv, ← rndData "N" (get "N") ty 0 pv]
  | 2 => return C "R" #[← rndData "L" (get "L") ty 0 pv]
  | 3 => return C "S" #[← rndData "L" (get "L") ty 0 pv, ← rndData "N" (get "N") ty 0 pv]
  | 4 => return C "T" #[← rndData "B" (get "B") ty 0 pv, ← rndData "N" (get "N") ty 0 pv]
  | _ => return C "P" #[← rndData "N" (get "N") ty 0 pv]

def addVar (vs : Std.HashMap String (Array Term)) (t v : String) : Std.HashMap String (Array Term) :=
  vs.insert t (((vs.get? t).getD #[]).push (.var v))

mutual
/-- A clause of H: 0 to 2 variables (tagged), 0 to 2 premises (one may be a goal with an `N` binder). -/
partial def rndClause (env : Std.HashMap String (Array Term)) (depth : Nat) : GM ClauseT := do
  let mut vs : Array String := #[]
  let mut sc := env
  -- a clause of H has its own type variable for `L`'s parameter
  if (sc.get? "T").isNone then
    let w ← fresh "w"
    vs := vs.push w
    sc := sc.insert "T" #[.var w]
  for _ in [0:← (choice #[0, 1, 1, 2] : RM Nat)] do
    let t ← (choice #["N", "N", "L", "B"] : RM String)
    let v ← fresh "v"
    vs := vs.push v
    sc := addVar sc t v
  let mut prems := #[]
  let np ← if depth < 1 then (choice #[0, 1, 1, 2] : RM Nat) else pure 0
  for _ in [0:np] do prems := prems.push (← rndGoal sc (depth + 1))
  let head ← (rndAtom sc : RM Term)
  return .mk s!"c{← fresh ""}" head vs.toList prems.toList

/-- A premise goal: with probability 1/4 an `N` binder of its own (a candidate below the root). -/
partial def rndGoal (env : Std.HashMap String (Array Term)) (_depth : Nat) : GM GoalT := do
  let mut eig := #[]
  let mut sc := env
  if (← (chance 250 : RM Bool)) then
    let e ← fresh "e"
    eig := eig.push e
    sc := addVar sc "N" e
    modify fun s => { s with tags := s.tags.insert e "N" }
  return .mk (← (rndAtom sc : RM Term)) eig.toList []
end

/-- The cases of a tag: (fields, term over the fields, the fields with a hypothesis). -/
def casesOf (tag : String) (fs : Array String) : Array (Array String × Term × Array String) :=
  match tag with
  | "N" => #[(#[], C "z", #[]), (#[fs[0]!], C "s" #[.var fs[0]!], #[fs[0]!])]
  | "L" => #[(#[], C "nil" #[.var "rT"], #[]), (#[fs[0]!, fs[1]!], C "cons" #[.var "rT", .var fs[0]!, .var fs[1]!], #[fs[1]!])]
  | _ => #[(#[], C "tt", #[]), (#[], C "ff", #[])]

/-- Clauses of H for the target `tgt` with the substitution `σ` (root binder ↦ term over clause variables) applied:
for one data binder `b` not in `σ`, one clause per case of its tag, with head `tgt[σ, b ↦ case term]` and, for a
recursive field (with probability 13/20), the premise `tgt[σ, b ↦ field]`. The binders not in `σ` (`rT` and the other
data binders) become fresh clause variables; in a premise, with probability 1/4, a binder after `b` gets its own
fresh variable (a generalised hypothesis is needed then). A case without a recursive field may (probability 7/10, at
most `depth` times) instead get the clauses of a second binder under `σ` extended: a proof nests two rules. -/
partial def seed (tgt : Term) (eigs : Array String) (data : Array String) (σ : Std.HashMap String Term)
    (depth : Nat) : GM (Array ClauseT) := do
  let free := data.filter (!σ.contains ·)
  if free.isEmpty then return #[]
  -- a binder the target mentions, if there is one
  let inTgt := free.filter (Term.varsOf tgt).contains
  let b ← (choice (if inTgt.isEmpty then free else inTgt) : RM String)
  let ib := eigs.idxOf b
  let tag := (← get).tags.getD b "N"
  let mut out := #[]
  let fsA ← fresh "x"
  let fsB ← fresh "x"
  for (fields, term, recs) in casesOf tag #[fsA, fsB] do
    -- the generalisation of the binders not in σ (binder names are unique in a forest: fresh per clause)
    let mut gen : Std.HashMap String Term := {}
    for e in eigs do
      unless σ.contains e || e == b do gen := gen.insert e (.var (← fresh "g"))
    let ty := (σ.get? "rT").getD (gen.getD "rT" (.var "rT"))
    let fields := fields.map (· ++ s!"_{(← get).k}")
    let term := (term.subst fun v => if v == "rT" then some ty else none).subst fun v =>
      if v == fsA then some (.var fields[0]!) else if v == fsB then some (.var fields[1]!) else none
    let recs := recs.map fun f => if f == fsA then fields[0]! else fields[1]!
    let σb := σ.insert b term
    let full := fun (m : Std.HashMap String Term) (v : String) => (m.get? v).orElse fun _ => gen.get? v
    if recs.isEmpty && depth > 0 && free.size > 1 && (← (chance 700 : RM Bool)) then
      out := out ++ (← seed tgt eigs data (σb.insert "rT" ty) (depth - 1))
      continue
    let head := tgt.subst (full σb)
    let mut prems : List GoalT := []
    let mut premTs : Array Term := #[]
    let mut extra : Array String := #[]
    for f in recs do
      if ← (chance 650 : RM Bool) then
        let mut m := σ.insert b (.var f)
        for e in eigs do
          if eigs.idxOf e > ib && !σ.contains e && (← (chance 250 : RM Bool)) then
            let w ← fresh "q"
            extra := extra.push w
            m := m.insert e (.var w)
        premTs := premTs.push (tgt.subst (full m))
        prems := prems ++ [.mk (tgt.subst (full m)) [] []]
    -- every variable left is a clause variable (the root binders are all substituted)
    let occ := (premTs.push head).foldl (fun acc t => acc.insertMany (Term.varsOf t)) ({} : Std.HashSet String)
    -- renamed apart: a variable from σ (a nested call) appears in several clauses
    let k ← fresh "_"
    let ren := fun (v : String) => if occ.contains v then some (Term.var (v ++ k)) else none
    let used := occ.toArray.map (· ++ k)
    let premsR := premTs.toList.map fun t => GoalT.mk (t.subst ren) [] []
    out := out.push (.mk s!"s{k}" (head.subst ren) (Forest.sortStrs used).toList premsR)
  return out

/-- A random forest: the root binds `rT` (a type, for `L`'s parameter), then 1 to 3 data binders of random tags with
0 to 2 hypotheses (plain atoms) placed among them, and has 2 to 4 clauses of H. -/
def rndProblem : RM (Forest × Tags) := do
  let go : GM Forest := do
    let mut eigs : Array String := #["rT"]
    let mut binders : Array (Bool × Nat) := #[(true, 0)]   -- (data?, index in eigs or hyps)
    let mut sc : Std.HashMap String (Array Term) := ({} : Std.HashMap String (Array Term)).insert "T" #[.var "rT"]
    let mut hyps : Array ClauseT := #[]
    let nd ← (choice #[1, 2, 2, 3] : RM Nat)
    let nh ← (rnd 0 2 : RM Nat)
    -- hypothesis slots: after the data binder with this index (1 to nd)
    let mut slots : Array Nat := #[]
    for _ in [0:nh] do slots := slots.push (← (rnd 1 nd : RM Nat))
    for i in [1:nd+1] do
      let t ← (choice #["N", "N", "L", "B", "B"] : RM String)
      let e ← fresh "r"
      eigs := eigs.push e
      binders := binders.push (true, eigs.size - 1)
      sc := addVar sc t e
      modify fun s => { s with tags := s.tags.insert e t }
      for sl in slots do
        if sl == i then
          hyps := hyps.push (.mk s!"h{← fresh ""}" (← (rndAtom sc : RM Term)) [] [])
          binders := binders.push (false, hyps.size - 1)
    -- the target mentions the root's data binders (probability 9/10 per data position that has one);
    -- of 20 draws, the first that mentions two data binders, else one, else the last
    let dataVs := (eigs.extract 1 eigs.size)
    let nOf := fun (t : Term) => (dataVs.filter (Term.varsOf t).contains).size
    let mut draws : Array Term := #[]
    for _ in [0:20] do draws := draws.push (← (rndAtom sc 900 : RM Term))
    let tgt := (draws.find? (nOf · ≥ 2)).getD ((draws.find? (nOf · ≥ 1)).getD draws.back!)
    let root : GoalT := .mk tgt eigs.toList hyps.toList
    let mut cs := #[]
    for _ in [0:← (rnd 1 3 : RM Nat)] do cs := cs.push (← rndClause {} 0)
    -- with probability 3/4, clauses of H that make the target provable by a rule: its cases on one data binder
    if ← (chance 750 : RM Bool) then
      let tags := (← get).tags
      let data := (eigs.extract 1 eigs.size).filter (tags.contains ·)
      cs := cs ++ (← seed tgt eigs data {} 2)
    match Forest.build root cs.toList with
    | .error e => panic! s!"generator: {e}"
    | .ok F =>
      -- the root's binder order
      let mut eigPos := Array.replicate eigs.size 0
      let mut F := F
      for h : p in [0:binders.size] do
        let (isData, k) := binders[p]
        if isData then eigPos := eigPos.set! k p
        else
          let c := F.goals[0]!.hyps[k]!
          F := { F with clauses := F.clauses.modify c fun cl => { cl with hypPos := some p } }
      pure { F with goals := F.goals.modify 0 fun g => { g with eigPos } }
  let (F, s) ← go.run {}
  return (F, s.tags)

/-- Add, for each goal position and each of its tagged binders, the rule of 6.9: its induction clause, one re-entry
position per case (fields fresh), and an induction hypothesis per recursive field: head the target with the binder at
the field and the binders after it renamed to fresh clause variables, premises the hypotheses after the binder (plain
atoms) under the same renaming. With `ihMutant`, the hypothesis keeps the binder itself (its Env then has it). -/
def addInduct (F : Forest) (tags : Tags) (ihMutant : Bool := false) : Forest := Id.run do
  let mut F := F
  let mut k := 0
  let G0 := F.goals.size
  for g in [0:G0] do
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
      let cid := F.clauses.size
      F := { F with clauses := F.clauses.push { name := s!"ind.{b}", head := .app "elim:induct" #[], vars := #[],
                                                 prems := #[], env := #[], localOf := none, elim := some .induct,
                                                 induct := some (g, b) } }
      let mut js := #[]
      let fsAll := #[s!"f{k}a", s!"f{k}b"]
      k := k + 1
      let cs := casesOf tag fsAll
      for h : i in [0:cs.size] do
        let (fields, term, ihFields) := cs[i]
        let fields := fields.map (· ++ s!"_{i}")
        let term := term.subst fun v => if fsAll.contains v then some (.var (v ++ s!"_{i}")) else none
        let ihFields := ihFields.map (· ++ s!"_{i}")
        let renvJ := if ihMutant && !ihFields.isEmpty then Forest.sortStrs (renv.push b) else renv
        let j := F.cases.size
        F := { F with cases := F.cases.push { elim := cid, idx := i, eig := fields,
                                              reentry := some { goal := g, binder := b, term, renv := renvJ } } }
        let mut hs := #[]
        for f in ihFields do
          let vars := after.map (· ++ s!"_ih{k}{i}{f}")
          let ren := fun (v : String) =>
            if v == b then (if ihMutant then none else some (Term.var f))
            else match after.idxOf? v with
              | some m => some (.var vars[m]!)
              | none => none
          let env := Forest.sortStrs (renvJ ++ fields)
          let mut prems := #[]
          for hh in afterHyps do
            let gid := F.goals.size
            F := { F with goals := F.goals.push { tgt := F.clauses[hh]!.head.subst ren, eig := #[], hyps := #[],
                                                  env := Forest.sortStrs (env ++ vars) } }
            prems := prems.push gid
          let c := F.clauses.size
          F := { F with clauses := F.clauses.push { name := s!"ih.{b}.{i}", head := gp.tgt.subst ren, vars, prems,
                                                     env, localOf := none, caseOf := some j } }
          hs := hs.push c
        F := { F with cases := F.cases.modify j fun cp => { cp with hyps := hs } }
        js := js.push j
      F := { F with clauses := F.clauses.modify cid fun c => { c with cases := js } }
  return F

def problemOf (seed : Nat) (ihMutant : Bool := false) : Forest :=
  let (F, tags) := (rndProblem.run ⟨seed.toUInt64 * 2654435761 + 9050⟩).1
  addInduct F tags ihMutant

def solve (P : Forest) (N : Nat) (opts : EncodeOptions := {}) : IO (Option (Array SkelNode)) := do
  let E := encode P N { opts with groundness := false }
  match ← runSolver E.cnf with
  | .unsat => return none
  | .sat m =>
    match readSkeleton P E.vars m with
    | .ok sk => return some sk
    | .error e => throw <| IO.userError s!"bad skeleton: {e}"

/-- The largest number of induction nodes on one branch of a skeleton. -/
def nesting (P : Forest) (sk : Array SkelNode) : Nat := Id.run do
  let mut d : Array Nat := Array.replicate sk.size 0
  let mut best := 0
  for n in sk do
    let mine := d[n.node]! + (if P.clauses[n.clause]!.induct.isSome then 1 else 0)
    best := max best mine
    for β in n.children ++ n.caseChildren do
      if β < d.size then d := d.set! β mine
  return best

/-- The `subst` check: the CNF plus "some node applies an induction clause on (g, b) while it is a re-entry child of
a rule on the same (g, b)" (its slot of b holds the case's term). -/
def substSat (P : Forest) (N : Nat) (mutant : Bool) : IO Bool := do
  if P.reentries.isEmpty then return false
  let E := encode P N { groundness := false, substMutant := mutant }
  if E.info.earlyExit then return false
  let V := E.vars
  let ((), F) := buildCNF (do
    let mut ts := #[]
    for a in [1:N] do
      for (j, g, b) in P.reentries do
        for c in [0:P.clauses.size] do
          unless P.clauses[c]!.induct == some (g, b) do continue
          let t ← CNF.newLit
          CNF.addClause #[t.neg, V.zc[a]![j]!]
          CNF.addClause #[t.neg, V.cl[a]![c]!]
          ts := ts.push t
    CNF.addClause ts) E.cnf
  match ← runSolver F with
  | .sat _ => return true
  | .unsat => return false

structure Stats where
  forests : Nat := 0
  withRules : Nat := 0
  total : Nat := 0
  provable : Nat := 0
  usesRule : Nat := 0
  nested : Nat := 0
  /-- Rule nodes in the proofs found, by tag of the binder: N, L, B. -/
  byTag : Array Nat := #[0, 0, 0]
  /-- Proofs that use an induction hypothesis. -/
  usesIH : Nat := 0
  mismatches : Array (Nat × Nat × Bool × Bool) := #[]
  /-- Mutation mismatches: link, ih, fresh; and the subst check (mutant sat, base sat). -/
  muts : Array Nat := #[0, 0, 0]
  sbMutant : Nat := 0
  sbBase : Nat := 0
  boundsViolations : Nat := 0
  errors : Array String := #[]

def Stats.add (a b : Stats) : Stats :=
  { forests := a.forests + b.forests, withRules := a.withRules + b.withRules, total := a.total + b.total,
    provable := a.provable + b.provable, usesRule := a.usesRule + b.usesRule, nested := a.nested + b.nested,
    byTag := (a.byTag.zip b.byTag).map (fun (x, y) => x + y), usesIH := a.usesIH + b.usesIH,
    mismatches := a.mismatches ++ b.mismatches, muts := (a.muts.zip b.muts).map (fun (x, y) => x + y),
    sbMutant := a.sbMutant + b.sbMutant, sbBase := a.sbBase + b.sbBase,
    boundsViolations := a.boundsViolations + b.boundsViolations, errors := a.errors ++ b.errors }

def tagIdx (P : Forest) (c : Nat) : Nat :=
  match P.clauses[c]!.cases[0]? with
  | some j => match P.cases[j]!.reentry with
    | some r => if r.term == C "z" then 0 else if r.term == C "tt" then 2 else 1
    | none => 0
  | none => 0

def chunk (seeds : List Nat) (maxN : Nat) : IO Stats := do
  let mut st : Stats := {}
  for seed in seeds do
    let P := problemOf seed
    let PM := problemOf seed (ihMutant := true)
    match P.check, PM.check with
    | .error e, _ | _, .error e => st := { st with errors := st.errors.push s!"seed {seed}: {e}" }; continue
    | .ok (), .ok () => pure ()
    st := { st with forests := st.forests + 1, withRules := st.withRules + (if P.reentries.isEmpty then 0 else 1) }
    let B := NodeBounds.compute P
    for N in [1:maxN+1] do
      let r := Reference.provable P N
      let s ← solve P N
      st := { st with total := st.total + 1, provable := st.provable + (if r then 1 else 0) }
      if s.isSome != r then st := { st with mismatches := st.mismatches.push (seed, N, r, s.isSome) }
      if let some sk := s then
        let rules := sk.filter (P.clauses[·.clause]!.induct.isSome)
        if !rules.isEmpty then
          st := { st with usesRule := st.usesRule + 1 }
          for n in rules do st := { st with byTag := st.byTag.modify (tagIdx P n.clause) (· + 1) }
        if sk.any (fun n => P.clauses[n.clause]!.caseOf.isSome && P.clauses[n.clause]!.name.startsWith "ih.") then
          st := { st with usesIH := st.usesIH + 1 }
        if nesting P sk ≥ 2 then st := { st with nested := st.nested + 1 }
        -- the model check of the node bounds: every node and case edge is live
        for n in sk do
          unless B.gpLive N n.node n.goal && B.clLive N n.node n.clause do
            st := { st with boundsViolations := st.boundsViolations + 1 }
          for (j, β) in P.clauses[n.clause]!.cases.zip n.caseChildren do
            unless B.zcLive β j do st := { st with boundsViolations := st.boundsViolations + 1 }
      -- the mutations, on forests with rules
      unless P.reentries.isEmpty do
        let sl ← solve P N { reentryLinkMutant := true }
        if sl.isSome != r then st := { st with muts := st.muts.modify 0 (· + 1) }
        let si ← solve PM N
        if si.isSome != r then st := { st with muts := st.muts.modify 1 (· + 1) }
        let sf ← solve P N { reentryFreshMutant := true }
        if sf.isSome != r then st := { st with muts := st.muts.modify 2 (· + 1) }
        if ← substSat P N true then st := { st with sbMutant := st.sbMutant + 1 }
        if ← substSat P N false then st := { st with sbBase := st.sbBase + 1 }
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

end M9cDiff

open M9cDiff in
def main (args : List String) : IO UInt32 := do
  let seeds := (args[0]? >>= String.toNat?).getD 600
  let workers := (args[1]? >>= String.toNat?).getD 4
  IO.println s!"solver: {← findSolver}"
  let t0 ← IO.monoMsNow
  let d ← run seeds 5 workers
  for e in d.errors do IO.println s!"ERROR {e}"
  for (s, N, r, x) in d.mismatches do IO.println s!"MISMATCH seed {s} N {N} ref {r} sat {x}"
  IO.println s!"differential with induction: {d.forests} forests ({d.withRules} with rules), {d.total} comparisons, \
    {d.provable} provable, {d.usesRule} proofs use a rule (rule nodes: N {d.byTag[0]!}, L {d.byTag[1]!}, \
    B {d.byTag[2]!}), {d.usesIH} use an induction hypothesis, {d.nested} nest two, {d.mismatches.size} mismatches \
    [{((← IO.monoMsNow) - t0) / 1000}s]"
  let okD := d.errors.isEmpty && d.mismatches.isEmpty && d.total ≥ 2500 && d.usesRule ≥ 100 && d.usesIH ≥ 50 &&
    d.nested ≥ 10
  IO.println s!"{if okD then "PASS" else "FAIL"} differential with induction (need ≥ 2500 comparisons, ≥ 100 proofs \
    using a rule, ≥ 50 using an induction hypothesis, ≥ 10 nesting two, 0 mismatches)"
  let okB := d.boundsViolations == 0
  IO.println s!"{if okB then "PASS" else "FAIL"} node bounds on models: {d.boundsViolations} violations"
  let names := #["binder slot linked, not substituted", "induction hypothesis at the binder itself",
                 "binders after it keep the parent's values"]
  let mut okM := true
  for h : i in [0:names.size] do
    let k := d.muts[i]!
    IO.println s!"{if k > 0 then "PASS" else "FAIL"} mutation {names[i]}: {k} mismatches"
    okM := okM && k > 0
  let okS := d.sbMutant > 0 && d.sbBase == 0
  IO.println s!"{if okS then "PASS" else "FAIL"} mutation a rule at a substituted slot: {d.sbMutant} instances with a \
    model the decoder rejects (without the mutation: {d.sbBase})"
  return if okD && okB && okM && okS then 0 else 1
