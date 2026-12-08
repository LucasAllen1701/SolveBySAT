/-
Milestone 9b-2 (M9_PLAN 6.12, amendment 6.13): differential tests on forests with excluded-middle clauses and
contradiction rules.

Random forests in 9b's style (`Test/M9bDiff.lean`): heads `Or(A, B)`, `Ex(A[ξ])`, `False`, plain atoms, and now
negations: a clause with head `False` and one premise (a hypothesis `¬A`), a goal with target `False` and one
hypothesis (a goal `¬A`), and `¬¬A`. They get 9b's elimination clauses (`Forest.addCases`), then in three variants:
- `em`: the excluded-middle clauses of every candidate (`Forest.addEm`, with `Forest.emCandidates`, the compiler's
  candidate function), each with its `Or.elim`, in its scope (fix A of 6.13: a candidate from a case hypothesis is
  local to that case position);
- `contra`: the contradiction rule of every proposition position (`Forest.addContra`, fix B of 6.13);
- `both`: the two, excluded middle first, as the compiler orders them.
The encoder (groundness off, as in the earlier differentials) is compared with `Reference` (extended with the
contradiction rule, a built-in clause of its goal position, and the resume premise of `¬tgt(g)`) at every N from 1
to 5: 0 mismatches. Reported: the comparisons whose proof uses an excluded-middle clause, a contradiction rule, both,
and those that nest two contradiction rules.

Mutation checks (6.12, 6.13), on the same forests; each must give mismatches:
- `link`: the parent link of `¬tgt(g)`'s resume premise dropped (the premise child's slots are its own, not those
  of the node that applied the rule);
- `scope`: `¬tgt(g)` usable outside its position `F_g`;
and on a hand forest with an induction (9c), the `sb` check: the CNF plus "a node resumes, through `¬tgt(g)`, a
re-entry child of a rule on (g, b) and applies that rule there" must be satisfiable with `contraSbMutant` (9c's sb
not carried along the resume edge) and unsatisfiable without it at every N up to 9, while the proof that uses the
contradiction rule inside the induction step is found without the mutation. (The decoder's excluded-middle mutation
`em` is checked in `Test/M9b2Lean.lean`: it acts in the decoder.)

Usage: `test_m9b2diff [seeds] [workers]`. Exit 0 iff every check passes.
-/
import SolveBySat
import Test.Util

open SolveBySat

namespace M9b2Diff

def xi : Term := .const "ξ"
def falseT : Term := .app "c:False" #[]

/-- Replace the placeholder `ξ` by `x`. -/
partial def bindXi (x : Term) : Term → Term
  | .app "ξ" #[] => x
  | .app s as => .app s (as.map (bindXi x))
  | t => t

/-- The splitting oracle of 9b: `Or(A, B)` into `A` and `B`, `Ex(A)` into `A[x/ξ]`. -/
def split : Term → Option CaseSplit
  | .app "c:Or" #[a, b] => some { kind := .or, cases := #[(false, fun _ => a), (false, fun _ => b)] }
  | .app "c:Ex" #[a] => some { kind := .ex, cases := #[(true, fun x => bindXi x a)] }
  | _ => none

partial def rndTerm (vs : Array Term) (d : Nat) : RM Term := do
  let r ← rnd 0 999
  if !vs.isEmpty && r < 500 then return ← choice vs
  if r < 800 || d ≥ 1 then return .const (← choice #["c:k1", "c:k2"])
  return .app "c:f" #[← rndTerm vs (d + 1)]

def rndPlain (vs : Array Term) (app : Bool) : RM Term := do
  let r ← rnd 0 999
  if app && r < 200 then return .app "app" #[.var "rA", ← rndTerm vs 0]
  return .app (← choice #["c:P", "c:Q", "c:R"]) #[← rndTerm vs 0]

/-- A head: a plain atom, a disjunction of two, an existential over one (with `ξ`), or `False` (with no premise:
`False` as a hypothesis). -/
def rndHead (vs : Array Term) (app : Bool) : RM Term := do
  let r ← rnd 0 999
  if r < 250 then return .app "c:Or" #[← rndPlain vs app, ← rndPlain vs app]
  if r < 420 then return .app "c:Ex" #[← rndPlain (vs.push xi |>.push xi) app]
  if r < 450 then return falseT
  rndPlain vs app

structure G where
  k : Nat := 0

abbrev GM := StateT G RM

def fresh (p : String) : GM String := modifyGet fun s => (s!"{p}{s.k + 1}", { s with k := s.k + 1 })

mutual
/-- A clause: with probability 1/5 a negation `¬A` (head `False`, one premise `A`, which is itself a negated goal
`¬B` with probability 1/4: `¬¬B`); else 9b's clause. -/
partial def rndClause (env : Array Term) (app : Bool) (depth : Nat) : GM ClauseT := do
  let mut vs : Array String := #[]
  for _ in [0:← (choice #[0, 0, 1, 1, 2] : RM Nat)] do vs := vs.push (← fresh "v")
  let scope := env ++ vs.map Term.var
  if ← (chance 200 : RM Bool) then
    let a ← if depth < 1 && (← (chance 250 : RM Bool)) then negGoal scope app (depth + 1)
      else pure (GoalT.mk (← (rndPlain scope app : RM Term)) [] [])
    return .mk s!"n{← fresh ""}" falseT vs.toList [a]
  let mut prems := #[]
  let np ← if depth < 1 then (choice #[0, 0, 1, 1, 2] : RM Nat) else pure 0
  for _ in [0:np] do prems := prems.push (← rndGoal scope app (depth + 1))
  let head ← (rndHead scope app : RM Term)
  return .mk s!"c{← fresh ""}" head vs.toList prems.toList

/-- A negated goal `¬B`: target `False`, one hypothesis `B`. -/
partial def negGoal (env : Array Term) (app : Bool) (_depth : Nat) : GM GoalT := do
  return .mk falseT [] [.mk s!"h{← fresh ""}" (← (rndPlain env app : RM Term)) [] []]

partial def rndGoal (env : Array Term) (app : Bool) (depth : Nat) : GM GoalT := do
  if ← (chance 150 : RM Bool) then return ← negGoal env app depth
  let mut eig := #[]
  if (← (chance 250 : RM Bool)) then eig := eig.push (← fresh "e")
  let scope := env ++ eig.map Term.var
  let mut hyps := #[]
  if (← (chance 300 : RM Bool)) && depth < 1 then hyps := hyps.push (← rndClause scope app (depth + 1))
  return .mk (← (rndPlain scope app : RM Term)) eig.toList hyps.toList
end

/-- A random forest: a root goal with eigenvariables `r1` and `rA` (its target `False` with probability 1/10:
then it has a hypothesis), 0 to 2 local hypotheses, and 2 to 4 clauses of H; then its elimination clauses. -/
def rndProblem : RM Forest := do
  let go : GM Forest := do
    let rootVs : Array Term := #[.var "r1"]
    let mut hyps := #[]
    for _ in [0:← (rnd 0 2 : RM Nat)] do hyps := hyps.push (← rndClause rootVs true 1)
    let tgt ← if ← (chance 100 : RM Bool) then
        hyps := hyps.push (.mk s!"h{← fresh ""}" (← (rndPlain rootVs true : RM Term)) [] [])
        pure falseT
      else (rndPlain rootVs true : RM Term)
    let root : GoalT := .mk tgt ["r1", "rA"] hyps.toList
    let mut cs := #[]
    for _ in [0:← (rnd 2 4 : RM Nat)] do cs := cs.push (← rndClause #[] false 0)
    match Forest.build root cs.toList with
    | .ok F => pure F
    | .error e => panic! s!"generator: {e}"
  return (← go.run {}).1

def rootEigs : Array String := #["r1", "rA"]

def baseOf (seed : Nat) : Forest :=
  ((rndProblem.run ⟨seed.toUInt64 * 2654435761 + 90602⟩).1).addCases split rootEigs

/-- The three variants: 0 `em`, 1 `contra`, 2 `both`. -/
def variant (F : Forest) : Nat → Forest
  | 0 => F.addEm rootEigs
  | 1 => F.addContra.1
  | _ => (F.addEm rootEigs).addContra.1

def solve (P : Forest) (N : Nat) (opts : EncodeOptions := {}) : IO (Option (Array SkelNode)) := do
  let E := encode P N { opts with groundness := false }
  match ← runSolver E.cnf with
  | .unsat => return none
  | .sat m =>
    match readSkeleton P E.vars m with
    | .ok sk => return some sk
    | .error e => throw <| IO.userError s!"bad skeleton: {e}"

def isEm (P : Forest) (c : Nat) : Bool := (P.clauses[c]!.name.startsWith "em") && P.clauses[c]!.elim.isSome

/-- The largest number of contradiction rules on one branch of a skeleton (a resume premise continues the branch). -/
def contraNesting (P : Forest) (sk : Array SkelNode) : Nat := Id.run do
  let mut d : Array Nat := Array.replicate sk.size 0
  let mut best := 0
  for n in sk do
    let mine := d[n.node]! + (if P.clauses[n.clause]!.contra.isSome then 1 else 0)
    best := max best mine
    for β in n.children ++ n.caseChildren do
      if β < d.size then d := d.set! β mine
  return best

structure Stats where
  forests : Nat := 0
  total : Nat := 0
  provable : Nat := 0
  /-- Proofs that use an excluded-middle clause, a contradiction rule, both, ¬tgt's resume, two nested rules. -/
  usesEm : Nat := 0
  usesContra : Nat := 0
  usesBoth : Nat := 0
  usesResume : Nat := 0
  nested : Nat := 0
  /-- Excluded-middle clauses by scope (global, goal, case), over the `em` forests. -/
  scopes : Array Nat := #[0, 0, 0]
  /-- Proofs that use an excluded-middle clause local to a case position (fix A). -/
  usesCaseEm : Nat := 0
  mismatches : Array (Nat × Nat × Nat × Bool × Bool) := #[]
  /-- Mutation mismatches: link, scope. -/
  muts : Array Nat := #[0, 0]
  boundsViolations : Nat := 0
  errors : Array String := #[]

def Stats.add (a b : Stats) : Stats :=
  { forests := a.forests + b.forests, total := a.total + b.total, provable := a.provable + b.provable,
    usesEm := a.usesEm + b.usesEm, usesContra := a.usesContra + b.usesContra, usesBoth := a.usesBoth + b.usesBoth,
    usesResume := a.usesResume + b.usesResume, nested := a.nested + b.nested,
    scopes := (a.scopes.zip b.scopes).map (fun (x, y) => x + y), usesCaseEm := a.usesCaseEm + b.usesCaseEm,
    mismatches := a.mismatches ++ b.mismatches, muts := (a.muts.zip b.muts).map (fun (x, y) => x + y),
    boundsViolations := a.boundsViolations + b.boundsViolations, errors := a.errors ++ b.errors }

def chunk (seeds : List Nat) (maxN : Nat) : IO Stats := do
  let mut st : Stats := {}
  for seed in seeds do
    let F0 := baseOf seed
    for v in [0:3] do
      let P := variant F0 v
      match P.check with
      | .error e => st := { st with errors := st.errors.push s!"seed {seed} variant {v}: {e}" }; continue
      | .ok () => pure ()
      st := { st with forests := st.forests + 1 }
      if v == 0 then
        for c in P.clauses do
          if c.name.startsWith "em" && c.elim.isNone && !(c.name.contains '.') then
            let i := if c.localOf.isSome then 1 else if c.caseOf.isSome then 2 else 0
            st := { st with scopes := st.scopes.modify i (· + 1) }
      let B := NodeBounds.compute P
      let hasContra := P.clauses.any (·.contra.isSome)
      for N in [1:maxN+1] do
        let r := Reference.provable P N
        let s ← solve P N
        st := { st with total := st.total + 1, provable := st.provable + (if r then 1 else 0) }
        if s.isSome != r then st := { st with mismatches := st.mismatches.push (seed, v, N, r, s.isSome) }
        if let some sk := s then
          let em := sk.any (isEm P ·.clause)
          let co := sk.any (P.clauses[·.clause]!.contra.isSome)
          if em then st := { st with usesEm := st.usesEm + 1 }
          if co then st := { st with usesContra := st.usesContra + 1 }
          if em && co then st := { st with usesBoth := st.usesBoth + 1 }
          if sk.any (P.clauses[·.clause]!.resumes) then st := { st with usesResume := st.usesResume + 1 }
          if contraNesting P sk ≥ 2 then st := { st with nested := st.nested + 1 }
          if sk.any fun n => isEm P n.clause && P.clauses[n.clause]!.caseOf.isSome then
            st := { st with usesCaseEm := st.usesCaseEm + 1 }
          -- the model check of the node bounds: every node and case edge is live
          for n in sk do
            unless B.gpLive N n.node n.goal && B.clLive N n.node n.clause do
              st := { st with boundsViolations := st.boundsViolations + 1 }
            for (j, β) in P.clauses[n.clause]!.cases.zip n.caseChildren do
              unless B.zcLive β j do st := { st with boundsViolations := st.boundsViolations + 1 }
        -- the mutations, on forests with contradiction rules
        if hasContra then
          let muts : Array EncodeOptions := #[{ contraLinkMutant := true }, { contraScopeMutant := true }]
          for h : i in [0:muts.size] do
            let sm ← solve P N muts[i]
            if sm.isSome != r then st := { st with muts := st.muts.modify i (· + 1) }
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

/-! ## The `sb` check (6.13): an induction inside a contradiction

Root `g`: binder `n` (a `Nat`-like type: `z`, `s(f)`), target `P(n)`; clauses of H `Pz: P(z)` and
`Pss: P(s(x)) ← P(x)`; 9c's induction rule on (g, n) (as in `Test/M9cDiff.lean`: case `z` re-enters g with `n := z`,
case `s` with `n := s(f)` and the hypothesis `P(f)`), and g's contradiction rule. Inside the step (a re-entry child α
with `n := s(f)`), the contradiction rule resumes g at α through `¬tgt(g)`. There `n`'s slot holds `s(f)`, so 9c's
rule must not apply (the decoder could not build it: its major premise is not a variable); 9c's sb, carried along the
resume edge, forbids it. The check is on the CNF, as 9c's `subst` check: "a node π resumes, through `¬tgt(g)`, a
re-entry child α of the rule, and π applies the rule" must be satisfiable only with the mutation. -/

def C (s : String) (as : Array Term := #[]) : Term := .app s!"c:{s}" as

/-- The hand forest, with its contradiction rules. -/
def sbForest : Forest := Id.run do
  let root : GoalT := .mk (C "P" #[.var "n"]) ["n"] []
  let pz : ClauseT := .mk "Pz" (C "P" #[C "z"]) [] []
  let pss : ClauseT := .mk "Pss" (C "P" #[C "s" #[.var "x"]]) ["x"] [.mk (C "P" #[.var "x"]) [] []]
  let .ok F := Forest.build root [pz, pss] | panic! "sbForest"
  let mut F := F
  -- the induction rule on (0, n): two re-entry positions, an induction hypothesis in the second
  let cid := F.clauses.size
  F := { F with clauses := F.clauses.push { name := "ind.n", head := .app "elim:induct" #[], vars := #[], prems := #[],
                                             env := #[], localOf := none, elim := some .induct, induct := some (0, "n") } }
  let j0 := F.cases.size
  F := { F with cases := F.cases.push { elim := cid, idx := 0, eig := #[],
                                        reentry := some { goal := 0, binder := "n", term := C "z", renv := #[] } } }
  let j1 := F.cases.size
  F := { F with cases := F.cases.push { elim := cid, idx := 1, eig := #["f_1"],
                                        reentry := some { goal := 0, binder := "n", term := C "s" #[.var "f_1"],
                                                          renv := #[] } } }
  let ih := F.clauses.size
  F := { F with clauses := F.clauses.push { name := "ih.n.1", head := C "P" #[.var "f_1"], vars := #[], prems := #[],
                                             env := #["f_1"], localOf := none, caseOf := some j1 } }
  F := { F with cases := F.cases.modify j1 fun cp => { cp with hyps := #[ih] } }
  F := { F with clauses := F.clauses.modify cid fun c => { c with cases := #[j0, j1] } }
  return F.addContra.1

/-- The `sb` check's CNF: the encoding plus "some α is a re-entry child of the rule on (0, n), applies g's
contradiction rule, its child β enters F_g, a node δ applies `¬tgt(g)` introduced at β, and its resumed premise π
applies the rule on (0, n)". -/
def sbSat (P : Forest) (N : Nat) (mutant : Bool) : IO Bool := do
  let E := encode P N { groundness := false, contraSbMutant := mutant }
  if E.info.earlyExit then return false
  let V := E.vars
  let some e := (List.range P.clauses.size).find? (P.clauses[·]!.induct == some (0, "n")) | return false
  let some kg := (List.range P.clauses.size).find? (P.clauses[·]!.contra == some 0) | return false
  let some hg := (List.range P.clauses.size).find? fun c =>
    P.clauses[c]!.resumes && P.clauses[c]!.prems == #[0] | return false
  let js := (P.reentries.filter fun (_, g, b) => g == 0 && b == "n").map (·.1)
  let ((), F) := buildCNF (do
    let mut ts := #[]
    for α in [1:N] do
      for β in [α+1:N] do
        for δ in [β:N] do
          for π in [δ+1:N] do
            let t ← CNF.newLit
            CNF.addClause (#[t.neg] ++ js.map (V.zc[α]![·]!))
            CNF.addClause #[t.neg, V.cl[α]![kg]!]
            CNF.addClause #[t.neg, V.y[(α, β, 0)]!]
            CNF.addClause #[t.neg, V.cl[δ]![hg]!]
            CNF.addClause #[t.neg, V.u[(δ, β)]!]
            CNF.addClause #[t.neg, V.y[(δ, π, 0)]!]
            CNF.addClause #[t.neg, V.cl[π]![e]!]
            ts := ts.push t
    CNF.addClause ts) E.cnf
  match ← runSolver F with
  | .sat _ => return true
  | .unsat => return false

end M9b2Diff

open M9b2Diff in
def main (args : List String) : IO UInt32 := do
  let seeds := (args.getD 0 "600").toNat!
  let workers := (args.getD 1 "4").toNat!
  let maxN := 5
  let mut ok := true
  let s ← run seeds maxN workers
  IO.println s!"9b-2 differentials: {s.forests} forests ({seeds} seeds × 3 variants: em, contra, both), \
    {s.total} comparisons at N = 1..{maxN}, {s.provable} provable"
  IO.println s!"  excluded-middle clauses in the em forests: global {s.scopes[0]!}, local to a goal position \
    {s.scopes[1]!}, local to a case position {s.scopes[2]!}"
  IO.println s!"  proofs using: excluded middle {s.usesEm} (one local to a case position: {s.usesCaseEm}), \
    a contradiction rule {s.usesContra}, both {s.usesBoth}, ¬tgt's resume {s.usesResume}, two nested rules {s.nested}"
  for e in s.errors do IO.println s!"  forest error: {e}"
  if !s.errors.isEmpty then ok := false
  if s.mismatches.isEmpty then IO.println "PASS differentials: 0 mismatches"
  else
    ok := false
    IO.println s!"FAIL differentials: {s.mismatches.size} mismatches (seed, variant, N, reference, encoder): \
      {s.mismatches.toList.take 10}"
  if s.boundsViolations == 0 then IO.println "PASS node bounds: every node of every proof found is live"
  else ok := false; IO.println s!"FAIL node bounds: {s.boundsViolations} violations"
  for (nm, k) in [("link", s.muts[0]!), ("scope", s.muts[1]!)] do
    if k > 0 then IO.println s!"PASS mutation {nm}: {k} mismatches"
    else ok := false; IO.println s!"FAIL mutation {nm}: no mismatch"
  if s.usesEm == 0 || s.usesContra == 0 || s.usesResume == 0 || s.usesCaseEm == 0 then
    ok := false; IO.println "FAIL coverage: some kind of proof never found"
  -- the sb check
  let P := sbForest
  match P.check with
  | .error e => ok := false; IO.println s!"FAIL sb forest: {e}"
  | .ok () =>
    let mut base := 0
    let mut mut_ := 0
    for N in [1:10] do
      if ← sbSat P N false then base := base + 1
      if ← sbSat P N true then mut_ := mut_ + 1
    if base == 0 && mut_ > 0 then
      IO.println s!"PASS mutation sb: the rule at a resumed re-entry child is possible with the mutation at {mut_} of 9 N, \
        never without it"
    else ok := false; IO.println s!"FAIL mutation sb: with the mutation at {mut_} N, without it at {base} N"
    -- and the reference agrees with the encoder on this forest
    let mut agree := true
    for N in [1:9] do
      let r := Reference.provable P N
      let sk ← solve P N
      if sk.isSome != r then agree := false
    if agree then IO.println "PASS sb forest: encoder and reference agree at N = 1..8"
    else ok := false; IO.println "FAIL sb forest: encoder and reference disagree"
  return if ok then 0 else 1
