/-
Milestone 9b (M9_PLAN 5.2): differential tests on forests with elimination clauses.

Random forests whose clause heads (global and local) include disjunctions `Or(A, B)`, existentials
`Ex(A[x])` and `False`, get their elimination clauses, case positions and `False.elim` from
`Forest.addCases` (pure, `SolveBySat/Forest.lean`). The encoder (groundness off, as in the earlier
differentials) is compared with `Reference` (extended with the three rules at the level of the proof class)
at every N from 1 to 5: 0 mismatches. Reported: the comparisons whose proof uses an elimination clause, and
those whose proof nests two.

The symbols: predicates `P(t)`, `Q(t)`, `R(t)` and the `app` atom `rA(t)` with the root eigenvariable `rA`;
terms `k1`, `k2`, `f(t)`, the root eigenvariable `r1` and clause variables. `Ex(A)` stands for `∃ x, A` with
`x` written as the constant `ξ` in `A` (no clause variable of the clause is under the binder).

Mutation checks (5.2), on the same forests: each must give mismatches (or, for `resumeIntro`, a model that
the decoder rejects):
- `resume`: the resume clauses and links dropped;
- `eigUncond`: the eigenvariable constraint without `¬rs`;
- `caseEig`: the case eigenvariable's code dropped;
- `resumeIntro`: `u` may name a resuming node. The proofs are the same, so the differential cannot see it;
  instead a CNF that also requires such a `u` must be satisfiable with the mutation and unsatisfiable
  without it (the decoder rejects such a model: a goal-local clause's proof is its introducer's free
  variable, and a resuming node introduces none of its goal's binders).

Fix 1 (M9_PLAN 6.5): a hand-made forest where the elimination clause comes from a local hypothesis and the
same goal position is entered twice on one branch, with the outer hypothesis needed inside the inner
instance. The proof (8 nodes) must be found, and `copies := false` must lose it.

Usage: `test_m9bdiff [seeds] [workers]`. Exit 0 iff every check passes.
-/
import SolveBySat
import Test.Util

open SolveBySat

namespace M9bDiff

def xi : Term := .const "ξ"

/-- Replace the placeholder `ξ` by `x`. -/
partial def bindXi (x : Term) : Term → Term
  | .app "ξ" #[] => x
  | .app s as => .app s (as.map (bindXi x))
  | t => t

/-- The splitting oracle: `Or(A, B)` into `A` and `B`, `Ex(A)` into `A[x/ξ]`. -/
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

/-- A head: a plain atom, a disjunction of two, an existential over one (with `ξ`), or `False`. -/
def rndHead (vs : Array Term) (app : Bool) : RM Term := do
  let r ← rnd 0 999
  if r < 300 then return .app "c:Or" #[← rndPlain vs app, ← rndPlain vs app]
  if r < 520 then return .app "c:Ex" #[← rndPlain (vs.push xi |>.push xi) app]
  if r < 560 then return .app "c:False" #[]
  rndPlain vs app

structure G where
  k : Nat := 0

abbrev GM := StateT G RM

def fresh (p : String) : GM String := modifyGet fun s => (s!"{p}{s.k + 1}", { s with k := s.k + 1 })

mutual
partial def rndClause (env : Array Term) (app : Bool) (depth : Nat) : GM ClauseT := do
  let mut vs : Array String := #[]
  for _ in [0:← (choice #[0, 0, 1, 1, 2] : RM Nat)] do vs := vs.push (← fresh "v")
  let scope := env ++ vs.map Term.var
  let mut prems := #[]
  let np ← if depth < 1 then (choice #[0, 0, 1, 1, 2] : RM Nat) else pure 0
  for _ in [0:np] do prems := prems.push (← rndGoal scope app (depth + 1))
  let head ← (rndHead scope app : RM Term)
  return .mk s!"c{← fresh ""}" head vs.toList prems.toList

partial def rndGoal (env : Array Term) (app : Bool) (depth : Nat) : GM GoalT := do
  let mut eig := #[]
  if (← (chance 250 : RM Bool)) then eig := eig.push (← fresh "e")
  let scope := env ++ eig.map Term.var
  let mut hyps := #[]
  if (← (chance 300 : RM Bool)) && depth < 1 then hyps := hyps.push (← rndClause scope app (depth + 1))
  return .mk (← (rndPlain scope app : RM Term)) eig.toList hyps.toList
end

/-- A random forest: a root goal with eigenvariables `r1` and `rA`, 0 to 2 local hypotheses, and 2 to 4
clauses of H; then its elimination clauses. -/
def rndProblem : RM Forest := do
  let go : GM Forest := do
    let rootVs : Array Term := #[.var "r1"]
    let mut hyps := #[]
    for _ in [0:← (rnd 0 2 : RM Nat)] do hyps := hyps.push (← rndClause rootVs true 1)
    let tgt ← (rndPlain rootVs true : RM Term)
    let root : GoalT := .mk tgt ["r1", "rA"] hyps.toList
    let mut cs := #[]
    for _ in [0:← (rnd 2 4 : RM Nat)] do cs := cs.push (← rndClause #[] false 0)
    match Forest.build root cs.toList with
    | .ok F => pure F
    | .error e => panic! s!"generator: {e}"
  return (← go.run {}).1

def problemOf (seed : Nat) : Forest :=
  ((rndProblem.run ⟨seed.toUInt64 * 2654435761 + 4242⟩).1).addCases split #["r1", "rA"]

def solve (P : Forest) (N : Nat) (opts : EncodeOptions := {}) : IO (Option (Array SkelNode)) := do
  let E := encode P N { opts with groundness := false }
  match ← runSolver E.cnf with
  | .unsat => return none
  | .sat m =>
    match readSkeleton P E.vars m with
    | .ok sk => return some sk
    | .error e => throw <| IO.userError s!"bad skeleton: {e}"

/-- The largest number of elimination nodes on one branch of a skeleton. -/
def nesting (P : Forest) (sk : Array SkelNode) : Nat := Id.run do
  let mut d : Array Nat := Array.replicate sk.size 0
  let mut best := 0
  for n in sk do
    let mine := d[n.node]! + (if P.clauses[n.clause]!.elim.isSome then 1 else 0)
    best := max best mine
    for β in n.children ++ n.caseChildren do
      if β < d.size then d := d.set! β mine
  return best

/-- The `resumeIntro` check: the CNF plus "some node uses a goal-local clause that is not built in, named
by `u` at a resuming node". -/
def resumeIntroSat (P : Forest) (N : Nat) (mutant : Bool) : IO Bool := do
  if P.cases.isEmpty then return false
  let E := encode P N { groundness := false, resumeIntroMutant := mutant }
  if E.info.earlyExit then return false
  let V := E.vars
  let ((), F) := buildCNF (do
    let mut ts := #[]
    for d in [0:N] do
      for g in [1:d+1] do
        for c in [0:P.clauses.size] do
          let cl := P.clauses[c]!
          if cl.localOf.isNone || cl.builtin then continue
          let t ← CNF.newLit
          CNF.addClause #[t.neg, V.u[(d, g)]!]
          CNF.addClause #[t.neg, V.rs[g]!]
          CNF.addClause #[t.neg, V.cl[d]![c]!]
          ts := ts.push t
    CNF.addClause ts) E.cnf
  match ← runSolver F with
  | .sat _ => return true
  | .unsat => return false

structure Stats where
  forests : Nat := 0
  withCases : Nat := 0
  total : Nat := 0
  provable : Nat := 0
  usesElim : Nat := 0
  nested : Nat := 0
  byKind : Array Nat := #[0, 0, 0, 0]
  mismatches : Array (Nat × Nat × Bool × Bool) := #[]
  /-- Mutation mismatches: resume, eigUncond, caseEig; and the resumeIntro check (mutant sat, base sat). -/
  muts : Array Nat := #[0, 0, 0]
  riMutant : Nat := 0
  riBase : Nat := 0
  boundsViolations : Nat := 0
  errors : Array String := #[]

def Stats.add (a b : Stats) : Stats :=
  { forests := a.forests + b.forests, withCases := a.withCases + b.withCases, total := a.total + b.total,
    provable := a.provable + b.provable, usesElim := a.usesElim + b.usesElim, nested := a.nested + b.nested,
    byKind := (a.byKind.zip b.byKind).map (fun (x, y) => x + y),
    mismatches := a.mismatches ++ b.mismatches, muts := (a.muts.zip b.muts).map (fun (x, y) => x + y),
    riMutant := a.riMutant + b.riMutant, riBase := a.riBase + b.riBase,
    boundsViolations := a.boundsViolations + b.boundsViolations, errors := a.errors ++ b.errors }

-- 9c added `.induct`; 9b's forests have no induction clause, so its count must stay 0 (checked below)
def kindIdx : ElimKind → Nat
  | .or => 0 | .ex => 1 | .falso => 2 | .induct => 3

def chunk (seeds : List Nat) (maxN : Nat) : IO Stats := do
  let mut st : Stats := {}
  for seed in seeds do
    let P := problemOf seed
    match P.check with
    | .error e => st := { st with errors := st.errors.push s!"seed {seed}: {e}" }; continue
    | .ok () => pure ()
    st := { st with forests := st.forests + 1, withCases := st.withCases + (if P.cases.isEmpty then 0 else 1) }
    let B := NodeBounds.compute P
    for N in [1:maxN+1] do
      let r := Reference.provable P N
      let s ← solve P N
      st := { st with total := st.total + 1, provable := st.provable + (if r then 1 else 0) }
      if s.isSome != r then st := { st with mismatches := st.mismatches.push (seed, N, r, s.isSome) }
      if let some sk := s then
        let elims := sk.filterMap (P.clauses[·.clause]!.elim)
        if !elims.isEmpty then
          st := { st with usesElim := st.usesElim + 1 }
          for k in elims do st := { st with byKind := st.byKind.modify (kindIdx k) (· + 1) }
        if nesting P sk ≥ 2 then st := { st with nested := st.nested + 1 }
        -- the model check of the node bounds (M9_PLAN 5.1): every node and case edge is live
        for n in sk do
          unless B.gpLive N n.node n.goal && B.clLive N n.node n.clause do
            st := { st with boundsViolations := st.boundsViolations + 1 }
          for (j, β) in P.clauses[n.clause]!.cases.zip n.caseChildren do
            unless B.zcLive β j do st := { st with boundsViolations := st.boundsViolations + 1 }
      -- the mutations, on forests with case positions
      unless P.cases.isEmpty do
        let muts : Array EncodeOptions := #[{ resumeMutant := true }, { eigUncondMutant := true },
                                            { caseEigMutant := true }]
        for h : i in [0:muts.size] do
          let sm ← solve P N muts[i]
          if sm.isSome != r then st := { st with muts := st.muts.modify i (· + 1) }
        if ← resumeIntroSat P N true then st := { st with riMutant := st.riMutant + 1 }
        if ← resumeIntroSat P N false then st := { st with riBase := st.riBase + 1 }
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

/-! ## Fix 1 (M9_PLAN 6.5): the same goal position entered twice on one branch

`L : ∀ n, ((A n ∨ B n) → T n) → S n`, `K : ∀ m, S (f m) → T m`, `MA : ∀ m, A m → T (f m)`,
`MB : ∀ m, B m → T (f m)`, goal `S k1`. The proof: `L` at `n := k1` enters the premise position `p`
(hypothesis `h : A k1 ∨ B k1`, target `T k1`); `K` gives `S (f k1)`; `L` at `n := f k1` enters `p` again
(target `T (f k1)`); there the *outer* `h` is split, and each case is closed by `MA` or `MB` with the case
hypothesis: 8 nodes. The inner instance's own hypothesis `A (f k1) ∨ B (f k1)` does not help. So the
elimination clause of `h`, introduced at the outer entry (`n = k1`), is applied at the inner instance
(`n = f k1`): without the copies, the case child's slot `n` is required to be both. -/

def P1 (t : Term) : String → Term := fun p => .app s!"c:{p}" #[t]
def V (n : String) : Term := .var n

def fix1Forest (copies : Bool) : Forest :=
  let n := V "n"
  let pGoal : GoalT := .mk (P1 n "T") [] [.mk "h" (.app "c:Or" #[P1 n "A", P1 n "B"]) [] []]
  let L : ClauseT := .mk "L" (P1 n "S") ["n"] [pGoal]
  let K : ClauseT := .mk "K" (P1 (V "m") "T") ["m"] [.mk (P1 (.app "c:f" #[V "m"]) "S") [] []]
  let MA : ClauseT := .mk "MA" (P1 (.app "c:f" #[V "ma"]) "T") ["ma"] [.mk (P1 (V "ma") "A") [] []]
  let MB : ClauseT := .mk "MB" (P1 (.app "c:f" #[V "mb"]) "T") ["mb"] [.mk (P1 (V "mb") "B") [] []]
  let root : GoalT := .mk (P1 (.const "c:k1") "S") [] []
  match Forest.build root [L, K, MA, MB] with
  | .ok F => F.addCases split #[] (falso := false) (copies := copies)
  | .error e => panic! e

end M9bDiff

open M9bDiff in
def main (args : List String) : IO UInt32 := do
  let seeds := (args[0]? >>= String.toNat?).getD 600
  let workers := (args[1]? >>= String.toNat?).getD 4
  IO.println s!"solver: {← findSolver}"
  let mut ok := true
  -- fix 1
  let F := fix1Forest true
  let FM := fix1Forest false
  let refMin := (List.range' 1 8).find? (Reference.provable F ·)
  let encMin ← (List.range' 1 8).toArray.findM? fun N => do return (← solve F N).isSome
  let lost := (← solve FM 8).isNone
  let refNoCopies := Reference.provable FM 8
  let ok1 := refMin == some 8 && encMin == some 8 && lost && refNoCopies
  IO.println s!"{if ok1 then "PASS" else "FAIL"} fix 1 (an elimination clause from a local hypothesis, its position \
    entered twice on one branch): least N reference {refMin}, encoder {encMin}; with the copies dropped the \
    encoder {if lost then "loses the proof" else "still proves it"} at N = 8 (the reference \
    {if refNoCopies then "proves it" else "does not"})"
  ok := ok && ok1
  -- the differentials
  let t0 ← IO.monoMsNow
  let d ← run seeds 5 workers
  for e in d.errors do IO.println s!"ERROR {e}"
  for (s, N, r, x) in d.mismatches do IO.println s!"MISMATCH seed {s} N {N} ref {r} sat {x}"
  IO.println s!"differential with cases: {d.forests} forests ({d.withCases} with case positions), {d.total} \
    comparisons, {d.provable} provable, {d.usesElim} proofs use an elimination clause (Or.elim {d.byKind[0]!}, \
    Exists.elim {d.byKind[1]!}, False.elim {d.byKind[2]!} nodes), {d.nested} nest two, \
    {d.mismatches.size} mismatches [{((← IO.monoMsNow) - t0) / 1000}s]"
  let okD := d.errors.isEmpty && d.mismatches.isEmpty && d.total ≥ 2500 && d.usesElim ≥ 100 && d.nested ≥ 10 &&
    d.byKind[3]! == 0
  IO.println s!"{if okD then "PASS" else "FAIL"} differential with cases (need ≥ 2500 comparisons, ≥ 100 proofs \
    using an elimination clause, ≥ 10 nesting two, 0 mismatches, 0 induction nodes: {d.byKind[3]!})"
  let okB := d.boundsViolations == 0
  IO.println s!"{if okB then "PASS" else "FAIL"} node bounds on models: {d.boundsViolations} violations"
  let names := #["resume links dropped", "eigenvariable constraint unconditional", "case eigenvariable code dropped"]
  let mut okM := true
  for h : i in [0:names.size] do
    let k := d.muts[i]!
    IO.println s!"{if k > 0 then "PASS" else "FAIL"} mutation {names[i]}: {k} mismatches"
    okM := okM && k > 0
  let okRI := d.riMutant > 0 && d.riBase == 0
  IO.println s!"{if okRI then "PASS" else "FAIL"} mutation u names a resuming node: {d.riMutant} instances with a \
    model the decoder rejects (without the mutation: {d.riBase})"
  ok := ok && okD && okB && okM && okRI
  return if ok then 0 else 1
