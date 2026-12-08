/-
Milestone 9a-5 (M9_PLAN 6.7, step 2; M9_DESIGN 6.5): tests of the middle variant of selection.

1. **Hand-made forests**, one per condition of the definition, each with its assertions:
   - `nonterm`: a clause-variable leaf at a non-term position (`Q(v, k)`, position 0 is context) is not reachable:
     no rule at `Q` position 0;
   - `binder`: a source symbol under a binder (`P(lam(T, f(bvar:0)))`) is not reachable: no rule at `P`;
   - `openTyped`: an open side (`x = k1`, `x` a variable of the source's own clause, type `T`): a node of type `T`
     gets its rule in `typed`, a node of type `U` does not (it does in `untyped`); with a polymorphic open side
     (type a clause variable) both do, and an eigenvariable type `rT` does not unify with `T`;
   - `leaf`: a clause-variable leaf of type `T` (`P(v)`) is an endpoint in `typed` (a source of type `T`), not in strict
     selection; of type `U` it is not one in `typed`, but is in `untyped`;
   - `strict`: strict selection's rules on a forest with a spine are exactly the expected keys (`P` subst 0,
     `g` congr 1), and every version contains them.
   On every hand forest: strict ⊆ `typed` ⊆ `untyped` ⊆ `reach` ⊆ liberal, by key.
   **Mutation checks**: each of `noReach`, `noStrict`, `noLeaf`, `noOpen`, `typeOff`, `typeInvert` (`Rules.select`'s
   `middleMutant`) must make at least one assertion fail.
2. **Differentials** (as `Test/M9Diff.lean`, whose generator is copied here): random forests get each version's
   rules (`Rules.select` with `middle`, the node types from the typing oracle for `typed`), `Rules.mkRule` and the
   equality core; the encoder is compared with `Reference` at every N from 1 to 5: 0 mismatches. The containments
   are also checked on every random forest.
3. **Reported, not a test**: on the same forests, how often the reference with the liberal rules has a proof at a
   lower N (up to 5) than with each version's.

Usage: `test_m9a5diff [seeds] [workers]`. Exit 0 iff every check passes.
-/
import SolveBySat
import Test.Util

open SolveBySat SolveBySat.Rules

namespace M9a5Diff

def L : Term := .const "lvl:L"
def T : Term := .const "c:T"
def U : Term := .const "c:U"
def k1 : Term := .const "c:k1"
def k2 : Term := .const "c:k2"
def k3 : Term := .const "c:k3"
def f (t : Term) : Term := .app "c:f" #[t]
def g (κ t : Term) : Term := .app "c:g" #[κ, t]
def P (t : Term) : Term := .app "c:P" #[t]
def Q (κ t : Term) : Term := .app "c:Q" #[κ, t]
def v (n : String) : Term := .var n

def sigs : Sigs := Std.HashMap.ofList [
  ("c:f/1", { mask := #[true], offset := 0 }),
  ("c:g/2", { mask := #[false, true], offset := 0 }),
  ("c:P/1", { mask := #[true], offset := 0 }),
  ("c:Q/2", { mask := #[false, true], offset := 0 }),
  ("c:Eq/4", { mask := #[false, false, true, true], offset := 1 }),
  ("app:rP/2", { mask := #[false, true], offset := 1 })]

/-- The typing oracle of `Test/M9Diff.lean`. -/
def typesOf (node : Term) (pos : Nat) : RuleTypes :=
  match node with
  | .app "c:g" as => { posLvl := L, posTy := as[0]!, resLvl := L, resTy := as[0]! }
  | .app "c:Q" as => { posLvl := L, posTy := as[0]! }
  | .app "c:Eq" as => { posLvl := as[0]!, posTy := as[1]! }
  | .app "c:f" _ => { posLvl := L, posTy := T, resLvl := L, resTy := T }
  | _ => let _ := pos; { posLvl := L, posTy := T }

/-- The node types for `typed`, from the typing oracle: a node's type is its parent's position type. -/
def oracleTypes (F : Forest) : Std.HashMap (Loc × Array Nat) Term :=
  (middleCandidates F sigs).foldl (init := {}) fun m (loc, q) =>
    match subtermAt (atomAt F loc) q.pop with
    | some parent => m.insert (loc, q) (typesOf parent q.back!).posTy
    | none => m

def keysOf (sel : Selection) : Array Key := sel.rules.map (·.1)

def has (ks : Array Key) (kind : Kind) (sym : String) (pos : Nat) : Bool :=
  ks.any fun k => k.kind == kind && k.symbol == sym && k.pos == pos

def subset (a b : Array Key) : Bool := a.all b.contains

/-- The selections of a forest: strict, the three versions and the liberal variant. -/
structure Sels where
  strict : Array Key
  typed : Array Key
  untyped : Array Key
  reach : Array Key
  liberal : Array Key

def sels (F : Forest) (types : Std.HashMap (Loc × Array Nat) Term) (mm : String := "") : Sels :=
  let m := fun (ver : Middle) => keysOf (select F sigs (middle := some ver) (nodeTypes := types) (middleMutant := mm))
  { strict := keysOf (select F sigs), typed := m .typed, untyped := m .untyped, reach := m .reach,
    liberal := keysOf (select F sigs (liberal := true)) }

def chain (s : Sels) : Bool :=
  subset s.strict s.typed && subset s.typed s.untyped && subset s.untyped s.reach && subset s.reach s.liberal

def build (root : GoalT) (cs : List ClauseT) : Forest :=
  match Forest.build root cs with
  | .ok F => F
  | .error e => panic! s!"hand forest: {e}"

/-- The goal position whose target is `t`. -/
def goalWith (F : Forest) (t : Term) : Nat :=
  ((Array.range F.goals.size).find? (F.goals[·]!.tgt == t)).getD 0

def eqA (τ a b : Term) : Term := eqAtom L τ a b

/-- The hand tests: (name, passed), with the mutation `mm`. -/
def handTests (mm : String) : Array (String × Bool) := Id.run do
  let mut out := #[]
  -- nonterm: a leaf at a non-term position (Q position 0), a source f(x) = k1
  do
    let F := build (.mk (P k2) ["r1"] []) [
      .mk "s" (eqA T (f (v "x")) k1) ["x"] [],
      .mk "c" (P k3) ["w"] [.mk (Q (v "w") k2) [] []]]
    let s := sels F {} mm
    out := out.push ("nonterm: no rule at Q position 0 (untyped)", !has s.untyped .subst "c:Q" 0)
    out := out.push ("nonterm: no rule at Q position 0 (reach)", !has s.reach .subst "c:Q" 0)
    out := out.push ("nonterm: chain", chain s)
  -- binder: a source symbol under a binder
  do
    let F := build (.mk (P (.app "lam" #[T, f (.const "bvar:0")])) ["r1"] []) [
      .mk "s" (eqA T (f (v "x")) k1) ["x"] []]
    let s := sels F {} mm
    out := out.push ("binder: no rule at P (untyped)", !has s.untyped .subst "c:P" 0)
    out := out.push ("binder: no rule at P (strict)", !has s.strict .subst "c:P" 0)
    out := out.push ("binder: chain", chain s)
  -- openTyped: an open side x = k1 at type T; P(k2) has type T, Q(U, k2) position 1 has type U
  do
    let F := build (.mk (P k2) ["r1", "rT"] []) [
      .mk "s" (eqA T (v "x") k1) ["x"] [],
      .mk "c" (P k3) [] [.mk (Q U k2) [] []]]
    let s := sels F (oracleTypes F) mm
    out := out.push ("openTyped: P subst 0 in typed (type T unifies)", has s.typed .subst "c:P" 0)
    out := out.push ("openTyped: no Q subst 1 in typed (type U does not)", !has s.typed .subst "c:Q" 1)
    out := out.push ("openTyped: Q subst 1 in untyped", has s.untyped .subst "c:Q" 1)
    out := out.push ("openTyped: nothing in strict", s.strict.isEmpty)
    out := out.push ("openTyped: chain", chain s)
  -- openTyped, polymorphic: the open side's type is a clause variable
  do
    let F := build (.mk (P k2) ["r1", "rT"] []) [
      .mk "s" (eqA (v "tv") (v "x") k1) ["tv", "x"] [],
      .mk "c" (P k3) [] [.mk (Q U k2) [] []]]
    let s := sels F (oracleTypes F) mm
    out := out.push ("openPoly: Q subst 1 in typed (a clause-variable type unifies)", has s.typed .subst "c:Q" 1)
    out := out.push ("openPoly: chain", chain s)
  -- openTyped, an eigenvariable type is rigid: Q(rT, k2) position 1 has type rT, the open side T
  do
    let F := build (.mk (Q (v "rT") k2) ["r1", "rT"] []) [
      .mk "s" (eqA T (v "x") k1) ["x"] []]
    let s := sels F (oracleTypes F) mm
    out := out.push ("openEig: no Q subst 1 in typed (rT is rigid)", !has s.typed .subst "c:Q" 1)
    out := out.push ("openEig: Q subst 1 in untyped", has s.untyped .subst "c:Q" 1)
    out := out.push ("openEig: chain", chain s)
  -- leaf: a clause-variable leaf; the source f(k1) = k2 at type T
  do
    let F := build (.mk (P k3) ["r1"] []) [
      .mk "s" (eqA T (f k1) k2) [] [],
      .mk "c" (P (f k3)) ["w"] [.mk (P (v "w")) [] []]]
    let gw := goalWith F (P (v "w"))
    let tyT : Std.HashMap (Loc × Array Nat) Term := ({} : Std.HashMap _ _).insert (.goal gw, #[0]) T
    let tyU : Std.HashMap (Loc × Array Nat) Term := ({} : Std.HashMap _ _).insert (.goal gw, #[0]) U
    let sT := sels F tyT mm
    let sU := sels F tyU mm
    out := out.push ("leaf: P subst 0 in typed (type T)", has sT.typed .subst "c:P" 0)
    out := out.push ("leaf: not in strict", !has sT.strict .subst "c:P" 0)
    out := out.push ("leaf: no P subst 0 in typed (type U)", !has sU.typed .subst "c:P" 0)
    out := out.push ("leaf: P subst 0 in untyped (type U)", has sU.untyped .subst "c:P" 0)
    out := out.push ("leaf: chain", chain sT && chain sU)
  -- strict: strict selection unchanged, P subst 0 and g congr 1 on the spine to f
  do
    let F := build (.mk (P (g T (f k3))) ["r1"] []) [
      .mk "s" (eqA T (f (v "x")) k1) ["x"] []]
    let s := sels F (oracleTypes F) mm
    let expect := #[(Kind.subst, "c:P", 0), (Kind.congr, "c:g", 1)]
    out := out.push ("strict: strict selection is exactly the spine's two rules",
      s.strict.size == 2 && expect.all fun (k, sym, p) => has s.strict k sym p)
    out := out.push ("strict: typed contains them", subset s.strict s.typed)
    out := out.push ("strict: chain", chain s)
  return out

/-! ## The random forests (the generator of `Test/M9Diff.lean`, copied) -/

partial def rndTerm (vs ks : Array Term) (d : Nat) : RM Term := do
  let r ← rnd 0 999
  if !vs.isEmpty && r < 450 then return ← choice vs
  if r < 700 || d ≥ 2 then return .const (← choice #["c:k1", "c:k1", "c:k2"])
  if r < 870 then return .app "c:f" #[← rndTerm vs ks (d + 1)]
  return .app "c:g" #[← choice ks, ← rndTerm vs ks (d + 1)]

def eqAtomR (vs ks : Array Term) : RM Term := do
  let τ ← if (← chance 800) then pure T else choice ks
  return eqAtom L τ (← rndTerm vs ks 0) (← rndTerm vs ks 0)

def rndAtom (vs ks : Array Term) (app : Bool) (eqP : Nat) : RM Term := do
  if ← chance eqP then return ← eqAtomR vs ks
  let r ← rnd 0 999
  if app && r < 250 then return .app "app" #[.var "rP", ← rndTerm vs ks 0]
  if r < 650 then return .app "c:P" #[← rndTerm vs ks 0]
  return .app "c:Q" #[← choice ks, ← rndTerm vs ks 0]

structure G where
  k : Nat := 0

abbrev GM := StateT G RM

def fresh (p : String) : GM String := modifyGet fun s => (s!"{p}{s.k + 1}", { s with k := s.k + 1 })

mutual
partial def rndClause (env : Array Term) (ks : Array Term) (app : Bool) (depth : Nat) (isH : Bool) : GM ClauseT := do
  let mut vs : Array String := #[]
  for _ in [0:← (choice #[0, 1, 1, 2] : RM Nat)] do vs := vs.push (← fresh "v")
  let mut ks := ks
  if isH && (← (chance 350 : RM Bool)) then
    let tv ← fresh "tv"
    vs := vs.push tv
    ks := ks.push (.var tv)
  let scope := env ++ (vs.filter (·.startsWith "v")).map Term.var
  let mut prems := #[]
  let np ← if depth < 1 then (choice #[0, 0, 1, 1, 2] : RM Nat) else pure 0
  for _ in [0:np] do prems := prems.push (← rndGoal scope ks app (depth + 1))
  let head ← (rndAtom scope ks app (if isH then 550 else 600) : RM Term)
  return .mk s!"c{← fresh ""}" head vs.toList prems.toList

partial def rndGoal (env : Array Term) (ks : Array Term) (app : Bool) (depth : Nat) : GM GoalT := do
  let mut eig := #[]
  if (← (chance 250 : RM Bool)) then eig := eig.push (← fresh "e")
  let scope := env ++ eig.map Term.var
  let mut hyps := #[]
  if (← (chance 300 : RM Bool)) && depth < 1 then hyps := hyps.push (← rndClause scope ks app (depth + 1) false)
  return .mk (← (rndAtom scope ks app 300 : RM Term)) eig.toList hyps.toList
end

def rndProblem : RM Forest := do
  let go : GM Forest := do
    let ks : Array Term := #[T, .const "c:U", .var "rT"]
    let rootVs : Array Term := #[.var "r1"]
    let mut hyps := #[]
    for _ in [0:← (rnd 0 2 : RM Nat)] do hyps := hyps.push (← rndClause rootVs ks true 1 false)
    let tgt ← (rndAtom rootVs ks true 450 : RM Term)
    let root : GoalT := .mk tgt ["r1", "rP", "rT"] hyps.toList
    let mut cs := #[]
    for _ in [0:← (rnd 3 5 : RM Nat)] do cs := cs.push (← rndClause #[] #[T, .const "c:U"] false 0 true)
    match Forest.build root cs.toList with
    | .ok F => pure F
    | .error e => panic! s!"generator: {e}"
  return (← go.run {}).1

def problemOf (seed : Nat) : Forest := (rndProblem.run ⟨seed.toUInt64 * 2654435761 + 9091⟩).1

/-- The forest with the rules of a selection (`none`: strict; `liberal`; or a middle version). -/
def withRules (F : Forest) (variant : String) (eqTrans : Bool) : Except String (Forest × Nat × Nat) := do
  let sel := match variant with
    | "liberal" => select F sigs (liberal := true)
    | "strict" => select F sigs
    | s => select F sigs (middle := Middle.ofString? s) (nodeTypes := oracleTypes F)
  let base := F.clauses.size
  let mut cs := #[]
  let mut congrIds := #[]
  for (key, occ) in sel.rules do
    let node := (subtermAt (atomAt F occ.loc) occ.path).get!
    let name := ruleName sigs key cs.size
    if key.kind == .congr then congrIds := congrIds.push (base + cs.size)
    cs := cs.push (mkRule F sigs key occ (typesOf node key.pos) name s!"{name}.")
  let F1 ← F.extend cs
  let core := selectCore F1 sel.sources congrIds #[] eqTrans
  let mut cc := #[]
  for (key, _) in core do
    let name := ruleName sigs key (cs.size + cc.size)
    cc := cc.push (mkCore key name s!"{name}.")
  let F2 ← F1.extend cc
  return (F2, base, cs.size + cc.size)

def solve (P : Forest) (N : Nat) : IO (Option (Array SkelNode)) := do
  let E := encode P N { groundness := false }
  match ← runSolver E.cnf with
  | .unsat => return none
  | .sat m =>
    match readSkeleton P E.vars m with
    | .ok sk => return some sk
    | .error e => throw <| IO.userError s!"bad skeleton: {e}"

def versions : Array String := #["typed", "untyped", "reach"]

structure Stats where
  forests : Nat := 0
  /-- Per version: comparisons, proofs, proofs using a generated rule, rules made, mismatches. -/
  cmp : Array Nat := #[0, 0, 0]
  prov : Array Nat := #[0, 0, 0]
  usesRule : Array Nat := #[0, 0, 0]
  rules : Array Nat := #[0, 0, 0]
  mismatches : Array (String × Nat × Nat × Bool × Bool) := #[]
  /-- Forests where the containment chain fails. -/
  chainFails : Array Nat := #[]
  /-- Per version: forests where the liberal rules give a proof at a lower N (≤ 5) than the version's. -/
  libLower : Array Nat := #[0, 0, 0]
  /-- Per version: forests where the version's rules give a proof at a lower N than strict selection's. -/
  midLower : Array Nat := #[0, 0, 0]
  /-- Forests where the liberal rules give a proof at a lower N than strict selection's. -/
  libLowerStrict : Nat := 0
  errors : Array String := #[]

def addA (a b : Array Nat) : Array Nat := (a.zip b).map fun (x, y) => x + y

def Stats.add (a b : Stats) : Stats :=
  { forests := a.forests + b.forests, cmp := addA a.cmp b.cmp, prov := addA a.prov b.prov,
    usesRule := addA a.usesRule b.usesRule, rules := addA a.rules b.rules, mismatches := a.mismatches ++ b.mismatches,
    chainFails := a.chainFails ++ b.chainFails, libLower := addA a.libLower b.libLower,
    midLower := addA a.midLower b.midLower, libLowerStrict := a.libLowerStrict + b.libLowerStrict,
    errors := a.errors ++ b.errors }

/-- The least N in 1..maxN at which the reference proves the forest (`maxN + 1` if none). -/
def leastRef (P : Forest) (maxN : Nat) : Nat :=
  ((List.range maxN).map (· + 1)).find? (Reference.provable P ·) |>.getD (maxN + 1)

def chunk (seeds : List Nat) (maxN : Nat) : IO Stats := do
  let mut st : Stats := {}
  for seed in seeds do
    let F := problemOf seed
    let eqTrans := seed % 3 != 0
    st := { st with forests := st.forests + 1 }
    unless chain (sels F (oracleTypes F)) do st := { st with chainFails := st.chainFails.push seed }
    let leastOf := fun (variant : String) => match withRules F variant eqTrans with
      | .ok (P, _, _) => some (leastRef P maxN)
      | .error _ => none
    let lLib := leastOf "liberal"
    let lStrict := leastOf "strict"
    if let (some a, some b) := (lLib, lStrict) then
      if a < b then st := { st with libLowerStrict := st.libLowerStrict + 1 }
    for h : i in [0:versions.size] do
      let ver := versions[i]
      match withRules F ver eqTrans with
      | .error e => st := { st with errors := st.errors.push s!"seed {seed} {ver}: {e}" }
      | .ok (P, base, n) =>
        st := { st with rules := st.rules.modify i (· + n) }
        let mut least := maxN + 1
        for N in [1:maxN+1] do
          let r := Reference.provable P N
          if r && least > maxN then least := N
          let s ← solve P N
          st := { st with cmp := st.cmp.modify i (· + 1), prov := st.prov.modify i (· + (if r then 1 else 0)) }
          if s.isSome != r then st := { st with mismatches := st.mismatches.push (ver, seed, N, r, s.isSome) }
          if let some sk := s then
            if sk.any (·.clause ≥ base) then st := { st with usesRule := st.usesRule.modify i (· + 1) }
        if let some a := lLib then
          if a < least then st := { st with libLower := st.libLower.modify i (· + 1) }
        if let some b := lStrict then
          if least < b then st := { st with midLower := st.midLower.modify i (· + 1) }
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

end M9a5Diff

open M9a5Diff in
def main (args : List String) : IO UInt32 := do
  let seeds := (args[0]? >>= String.toNat?).getD 600
  let workers := (args[1]? >>= String.toNat?).getD 4
  let mut ok := true
  -- 1. the hand-made forests
  let base := handTests ""
  for (n, p) in base do
    IO.println s!"{if p then "PASS" else "FAIL"} hand {n}"
    ok := ok && p
  for mm in #["noReach", "noStrict", "noLeaf", "noOpen", "typeOff", "typeInvert"] do
    let fails := (handTests mm).filter (!·.2)
    let caught := !fails.isEmpty
    IO.println s!"{if caught then "PASS" else "FAIL"} mutation {mm} caught by {fails.size} assertions{
      if caught then s!" (first: {fails[0]!.1})" else ""}"
    ok := ok && caught
  -- 2. the differentials, with each version
  IO.println s!"solver: {← findSolver}"
  let t0 ← IO.monoMsNow
  let d ← run seeds 5 workers
  for e in d.errors do IO.println s!"ERROR {e}"
  for (ver, s, N, r, x) in d.mismatches do IO.println s!"MISMATCH {ver} seed {s} N {N} ref {r} sat {x}"
  for s in d.chainFails do IO.println s!"FAIL containment chain on seed {s}"
  for h : i in [0:versions.size] do
    let good := d.mismatches.all (·.1 != versions[i]) && d.cmp[i]! ≥ 2500 && d.usesRule[i]! ≥ 100
    IO.println s!"{if good then "PASS" else "FAIL"} differential {versions[i]}: {d.forests} forests, {d.rules[i]!} rules, \
      {d.cmp[i]!} comparisons, {d.prov[i]!} provable, {d.usesRule[i]!} proofs use a generated rule, \
      {(d.mismatches.filter (·.1 == versions[i])).size} mismatches (need ≥ 2500 comparisons, ≥ 100 using a rule, 0 mismatches)"
    ok := ok && good
  let okC := d.chainFails.isEmpty && d.errors.isEmpty
  IO.println s!"{if okC then "PASS" else "FAIL"} strict ⊆ typed ⊆ untyped ⊆ reach ⊆ liberal on {d.forests} random forests"
  ok := ok && okC
  -- 3. reported, not a test
  IO.println s!"reported: liberal rules give a proof at a lower N (≤ 5) than strict selection's on {d.libLowerStrict} of {d.forests} forests"
  for h : i in [0:versions.size] do
    IO.println s!"reported: liberal rules give a proof at a lower N (≤ 5) than {versions[i]}'s on {d.libLower[i]!} of \
      {d.forests} forests; {versions[i]} lower than strict on {d.midLower[i]!}"
  IO.println s!"[{((← IO.monoMsNow) - t0) / 1000}s]"
  return if ok then 0 else 1
