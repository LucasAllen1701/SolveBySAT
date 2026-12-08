/-
SolveBySat.Reference: a brute-force backward-chaining prover over forests, used as a test
oracle (port of `ref` in `reference/diff.py`).

It enumerates proof trees of at most `N` nodes with real syntactic unification and an
occurs check. Eigenvariables become fresh constants, clause variables fresh unification
variables; after a complete proof, each clause variable's value may mention only the
eigenvariables in scope at the node that created it. Groundness is not checked (the
differential test switches it off on the encoder side too). Pure: no `Lean.Meta`.

Terms with binders (milestone 4): `lam`/`pi` over de Bruijn `bvar:i` leaves. Unification
is plain first-order unification on these de Bruijn terms (`bvar:i` is a constant, so
equal means α-equivalent), with the rule that a variable never takes an open value:
after a complete proof, every clause variable's fully resolved value must be closed.
Values are closed, so substituting them under binders needs no shifting.
-/
import SolveBySat.Forest
import Std.Data.HashMap

namespace SolveBySat.Reference

abbrev Subst := Std.HashMap String Term
abbrev Env := Std.HashMap String Term

partial def walk (s : Subst) : Term → Term
  | .var n => match s[n]? with
    | some t => walk s t
    | none => .var n
  | t => t

partial def occurs (s : Subst) (v : String) (t : Term) : Bool :=
  match walk s t with
  | .var n => n == v
  | .app _ as => as.any (occurs s v)

partial def unify (a b : Term) (s : Subst) : Option Subst :=
  match walk s a, walk s b with
  | .var x, .var y => if x == y then some s else bind x (.var y)
  | .var x, t => bind x t
  | t, .var y => bind y t
  | .app f as, .app g bs =>
    if f != g || as.size != bs.size then none
    else (as.zip bs).foldlM (fun s (x, z) => unify x z s) s
where
  bind (x : String) (t : Term) : Option Subst :=
    if occurs s x t then none else some (s.insert x t)

def inst (env : Env) (t : Term) : Term := t.subst (env[·]?)

def eigPrefix := "ev#"

/-- 9c-2: the key that marks, in a goal position's environment, a binder whose slot a re-entry at it set (the
encoder's sb). Not a variable name (variables have no `:`). -/
def sbKey (b : String) : String := s!"sb:{b}"

partial def eigsOf (s : Subst) (t : Term) : Std.HashSet String :=
  match walk s t with
  | .var _ => {}
  | .app f as =>
    let r : Std.HashSet String := if f.startsWith eigPrefix then ({} : Std.HashSet String).insert f else {}
    as.foldl (fun r a => r.insertMany (eigsOf s a)) r

/-- Resolve a term through the substitution, all the way down. -/
partial def resolve (s : Subst) (t : Term) : Term :=
  match walk s t with
  | .var n => .var n
  | .app f as => .app f (as.map (resolve s))

structure St where
  uid : Nat := 0
  s : Subst := {}
  /-- For each clause-variable instance, the eigenvariables in scope where it was made. -/
  allowed : Std.HashMap String (Std.HashSet String) := {}
  /-- Instantiated rigid template positions of the nodes of the proof (the encoder's rigid
  and value objects): grounding candidates, resolved at the end. -/
  used : Array Term := #[]
  /-- Eigenvariables introduced at the nodes of the proof (grounding candidates). -/
  eigs : Array Term := #[]

/-- Non-variable, non-ground subterms of a template (its rigid positions). For an atom
(`atom := true`) the atom itself is not a position. -/
partial def rigidPositions (t : Term) (atom : Bool) : Array Term :=
  let here := if atom || t.isVar || t.isGround then #[] else #[t]
  t.args.foldl (fun acc a => acc ++ rigidPositions a false) here

/-- Ground subterms of the arguments of a template (the encoder's ground objects). -/
partial def groundSubterms (t : Term) : Array Term :=
  t.args.foldl (fun acc a => acc ++ (if a.isGround then #[a] else #[]) ++ groundSubterms a) #[]

/-- Ground objects of the forest that may ground a variable (SPEC §6.8): every ground
subterm of every target, head and data value (below the value itself), of term kind. -/
def groundCands (P : Forest) : Array Term :=
  let fromAtoms := (P.goals.map (·.tgt) ++ P.clauses.map (·.head)).flatMap groundSubterms
  let fromValues := P.clauses.filterMap (·.dataVal) |>.flatMap groundSubterms
  (fromAtoms ++ fromValues).filter (·.isTermKind)

mutual
/-- Search for proofs of goal position `g` within `budget` nodes. `k st used` is called
for each proof found with the resulting state and its number of nodes; the search
succeeds as soon as some continuation does. A data position (SPEC §6.9) is proved by a
data clause, whose value is unified with the variable being built; proposition
positions only by proof clauses. Data children of a clause are optional. -/
partial def prove (P : Forest) (g : Nat) (env : Env) (ctx : Array (Nat × Env))
    (scope : Std.HashSet String) (st : St) (budget : Nat) (k : St → Nat → Bool) : Bool := Id.run do
  if budget < 1 then return false
  let gp := P.goals[g]!
  let mut envg := env
  let mut st := st
  let mut sc := scope
  for b in gp.eig do
    st := { st with uid := st.uid + 1 }
    let e := s!"{eigPrefix}{st.uid}"
    envg := envg.insert b (.const e)
    sc := sc.insert e
    st := { st with eigs := st.eigs.push (.const e) }
  let ctx2 := ctx ++ gp.hyps.map (·, envg)
  return attempt P g envg ctx2 sc st budget k

/-- Apply one clause to the instance of goal position `g` under `envg`, in the context `ctx2`, with
the eigenvariables `sc` in scope. A node that enters `g` calls it after introducing `g`'s binders; a case
child (9b) calls it on its parent's instance, with the case hypotheses added. An elimination clause
(9b, M9_PLAN 5.1) applies at every proposition position with no head to match: its premises and data
positions are proved as for any clause, then each case is proved on the same instance, with the case
hypotheses (instantiated by the clause's values, through the case position's copies) and, for
`Exists.elim`, a fresh eigenvariable in scope only there. -/
partial def attempt (P : Forest) (g : Nat) (envg : Env) (ctx2 : Array (Nat × Env))
    (sc : Std.HashSet String) (st : St) (budget : Nat) (k : St → Nat → Bool) : Bool := Id.run do
  if budget < 1 then return false
  let gp := P.goals[g]!
  let goal := inst envg gp.tgt
  let tgtPos := (rigidPositions gp.tgt true).map (inst envg)
  let globals := (List.range P.clauses.size).toArray.filter (P.clauses[·]!.isGlobal)
  -- 9b-2: the contradiction rule of g, a built-in clause of g (its Env is g's instance)
  let contra := (List.range P.clauses.size).toArray.filter fun c => P.clauses[c]!.contra == some g
  for (c, envc) in contra.map (·, envg) ++ ctx2 ++ globals.map (·, ({} : Env)) do
    let cl := P.clauses[c]!
    if cl.dataVal.isSome != gp.dataVar.isSome then continue
    -- 9c: an induction clause applies only at its goal position, where its binder holds an eigenvariable;
    -- 9c-2: one introduced by entering g or by a re-entry before b, not one a re-entry at b set (a listed
    -- principle's case term may be a bare field, as `Nat.strongRecOn`'s is)
    if let some (g0, b) := cl.induct then
      if g0 != g then continue
      if envg.contains (sbKey b) then continue
      match walk st.s (envg.getD b (.var b)) with
      | .app f #[] => unless f.startsWith eigPrefix do continue
      | _ => continue
    let mut envc := envc
    let mut st1 := st
    for v in cl.vars do
      st1 := { st1 with uid := st1.uid + 1 }
      let x := s!"_{st1.uid}"
      envc := envc.insert v (.var x)
      st1 := { st1 with allowed := st1.allowed.insert x sc }
    let some s1 := (if cl.elim.isSome then some st1.s else unify goal (inst envc cl.head) st1.s) | continue
    -- a data node: the variable being built equals the value
    let mut s1 := s1
    let mut valPos : Array Term := #[]
    if let (some b, some v) := (gp.dataVar, cl.dataVal) then
      let some s2 := unify (inst envg (.var b)) (inst envc v) s1 | continue
      s1 := s2
      valPos := #[inst envc v] ++ (rigidPositions v true).map (inst envc)
    let st2 := { st1 with s := s1,
                          used := st1.used ++ tgtPos ++ (rigidPositions cl.head true).map (inst envc) ++ valPos }
    let n := cl.prems.size
    let dps := cl.dataPos
    let ncs := cl.cases.size
    let rec kids (i : Nat) (st : St) (used : Nat) : Bool :=
      if i < n then
        -- 9b-2: the premise of ¬tgt(g) resumes g at the instance where the contradiction rule applied (its Env,
        -- sb marks included), in the context and scope of this node, with no binders introduced
        if cl.resumes then
          attempt P cl.prems[i]! envc ctx2 sc st (budget - used - (n - i - 1) - ncs)
            (fun st' u2 => kids (i + 1) st' (used + u2))
        else
        prove P cl.prems[i]! envc ctx2 sc st (budget - used - (n - i - 1) - ncs)
          (fun st' u2 => kids (i + 1) st' (used + u2))
      else if i < n + dps.size then
        kids (i + 1) st used ||
          prove P dps[i - n]!.2 envc ctx2 sc st (budget - used - ncs)
            (fun st' u2 => kids (i + 1) st' (used + u2))
      else if i < n + dps.size + ncs then
        -- 9b: case child `i - n - dps.size`: the same instance, with the case hypotheses
        let cp := P.cases[cl.cases[i - n - dps.size]!]!
        -- 9c: a re-entry child: g's binders before b keep their values, b is the case's term over fresh
        -- eigenvariables (the fields), the binders after b are fresh, and g's clauses from binders after b are
        -- introduced again, with the induction hypotheses (Env: the values before b and the fields)
        if let some r := cp.reentry then Id.run do
          let ib := P.eigIndex g r.binder
          let mut st := st
          let mut scj := sc
          let mut envj : Env := {}
          for v in r.renv do envj := envj.insert v (envg.getD v (.var v))
          for f in cp.eig do
            st := { st with uid := st.uid + 1 }
            let e := s!"{eigPrefix}{st.uid}"
            envj := envj.insert f (.const e)
            scj := scj.insert e
            st := { st with eigs := st.eigs.push (.const e) }
          let mut envg' := (envg.insert r.binder (inst envj r.term)).insert (sbKey r.binder) (.const "sb")
          st := { st with used := st.used ++ (rigidPositions r.term false).map (inst envj) }
          for v in gp.eig do
            if P.eigIndex g v ≤ ib then continue
            st := { st with uid := st.uid + 1 }
            let e := s!"{eigPrefix}{st.uid}"
            envg' := (envg'.insert v (.const e)).erase (sbKey v)
            scj := scj.insert e
            st := { st with eigs := st.eigs.push (.const e) }
          let again := gp.hyps.filter fun h => match P.clauses[h]!.hypPos with
            | some p => p > ib
            | none => false
          let ctxj := ctx2 ++ again.map (·, envg') ++ cp.hyps.map (·, envj)
          return attempt P g envg' ctxj scj st (budget - used - (n + dps.size + ncs - i - 1))
            (fun st' u2 => kids (i + 1) st' (used + u2))
        else Id.run do
          let mut envj : Env := {}
          for (v', v) in cp.frame do envj := envj.insert v' (inst envc (.var v))
          let mut st := st
          let mut scj := sc
          for b in cp.eig do
            st := { st with uid := st.uid + 1 }
            let e := s!"{eigPrefix}{st.uid}"
            envj := envj.insert b (.const e)
            scj := scj.insert e
            st := { st with eigs := st.eigs.push (.const e) }
          let ctxj := ctx2 ++ cp.hyps.map (·, envj)
          return attempt P g envg ctxj scj st (budget - used - (n + dps.size + ncs - i - 1))
            (fun st' u2 => kids (i + 1) st' (used + u2))
      else k st used
    if kids 0 st2 1 then return true
  return false

end

/-- Scope and closed values (milestones 1 and 4). -/
def scopeOk (st : St) : Bool :=
  st.allowed.toList.all fun (v, ok) =>
    (eigsOf st.s (.var v)).toList.all ok.contains && !(resolve st.s (.var v)).isOpen

/-- Groundness (SPEC §6.8, untyped): every clause variable of the proof equals a candidate:
an instantiated rigid position of a node of the proof, a ground object, or an
eigenvariable of a node of the proof. A variable that unification left open may be
equated with any candidate (the encoder may choose any), so the search tries each. -/
partial def groundSearch (gc : Array Term) (st : St) : Bool :=
  let cands := ((st.used ++ st.eigs).map (resolve st.s)).filter (!·.isOpen) ++ gc
  match st.allowed.toList.find? (fun (v, _) => !cands.contains (resolve st.s (.var v))) with
  | none => scopeOk st
  | some (v, _) =>
    let r := resolve st.s (.var v)
    cands.any fun c => match unify r c st.s with
      | some s' => groundSearch gc { st with s := s' }
      | none => false

/-- Is there a proof of the root goal with at most `N` nodes? -/
def provable (P : Forest) (N : Nat) (groundness : Bool := false) : Bool :=
  let gc := groundCands P
  prove P 0 {} #[] {} {} N fun st _ =>
    if groundness then groundSearch gc st else scopeOk st

end SolveBySat.Reference
