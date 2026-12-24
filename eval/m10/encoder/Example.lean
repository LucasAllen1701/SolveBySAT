/-
10e-1 step 4 (M10_PLAN 7.9): the data behind ENCODER.md's section 12, printed from the encoder's own data structures for
both versions of the example: the forest, the pairs of the static match test, the node bounds, the objects and labels,
the sizes per family, and the answers; for the provable version, the model and the decoded term.

Run (compiled): `lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so eval/m10/encoder/Example.lean`.
Its output is kept in `eval/m10/encoder/example.txt`. The options are those of the calls: the tactic's defaults with
`(rewrite := false) (cases := false)`, through the tactic's own functions.
-/
import SolveBySat

open Lean Meta Elab Command SolveBySat

namespace EncoderExample

/-- An object, as ENCODER.md writes it: `o@node`. -/
def objName (P : Forest) : Obj → String
  | .ground t => s!"ground {t}"
  | .slot a side n => s!"{n}@{a} ({if side == .goal then "goal" else "clause"} slot)"
  | .rigid a side tid path sym _ =>
    let t := if side == .goal then P.goals[tid]!.tgt else P.clauses[tid]!.head
    let sub := path.foldl (fun (t : SolveBySat.Term) i => t.args[i]!) t
    s!"{sub}@{a} (rigid, {if side == .goal then s!"target of g{tid}" else s!"head of {P.clauses[tid]!.name}"}, {sym.1}/{sym.2})"
  | o => s!"{repr o}"

def bits (m : Array Bool) (l : Array BLit) : String :=
  String.join (l.toList.map fun b => if BLit.eval m b then "1" else "0")

/-- Solve a CNF; the answer and the time in ms. -/
def solve (F : CNF) : IO (SatResult × Nat) := do
  let t ← IO.monoMsNow
  let r ← runSolver F
  return (r, (← IO.monoMsNow) - t)

def ans : SatResult → String
  | .sat _ => "SAT"
  | .unsat => "UNSAT"

def report (label : String) (goal : Expr) : MetaM Unit := do
  IO.println s!"\n======== {label} ========"
  let o0 ← getOptions
  let o := CasesLevel.off.set (RewriteLevel.off.set o0)
  let C ← withOptions (fun _ => o) <| compile goal #[] (compileOptionsOf o)
  let enc := encodeOptionsOf o
  let P := C.forest
  let gn := fun (g : Nat) => s!"g{g}"
  let cn := fun (c : Nat) => s!"c{c}:{P.clauses[c]!.name}"
  IO.println s!"root goal: {← ppExpr C.goalType}"
  IO.println s!"\n-- the forest: {P.goals.size} goal positions, {P.clauses.size} clauses, {P.cases.size} case positions, {C.rules.size} rules"
  for h : g in [0:P.goals.size] do
    let G := P.goals[g]
    IO.println s!"{gn g}: target {G.tgt}; eigenvariables {G.eig}; local clauses {G.hyps.map cn}; inherits {G.env}; data position: {G.dataVar.isSome}"
  for h : c in [0:P.clauses.size] do
    let K := P.clauses[c]
    IO.println s!"{cn c}: head {K.head}; clause variables {K.vars}; premises {K.prems.map gn}; local to {K.localOf.map gn}; built-in: {K.builtin}; data positions {K.dataPos.size}; data clause: {K.dataVal.isSome}"
  IO.println s!"variable types: {P.varTypes.map fun (b, t) => s!"{b} : {t.elim "?" SolveBySat.Term.toString}"}"
  IO.println "\n-- the static match test (Forest.canMatch): clause ▷ goal positions"
  for c in [0:P.clauses.size] do
    IO.println s!"{cn c} ▷ {(Array.range P.goals.size).filter (P.canMatch true · c) |>.map gn}"
  let B := enc.bounds P
  let N := 4
  IO.println "\n-- the node bounds: d, s of positions; cd, cs of clauses"
  for g in [0:P.goals.size] do IO.println s!"{gn g}: d = {B.d[g]!}, s = {B.s[g]!}"
  for c in [0:P.clauses.size] do IO.println s!"{cn c}: cd = {B.cd[c]!}, cs = {B.cs[c]!}"
  IO.println s!"live at N = {N}:"
  for a in [0:N] do
    IO.println s!"  node {a}: gp {(Array.range P.goals.size).filter (B.gpLive N a ·) |>.map gn}; cl {(Array.range P.clauses.size).filter (B.clLive N a ·) |>.map cn}"
  let t0 ← IO.monoMsNow
  let E := encode P N enc
  let nv := E.cnf.nVars
  let tEnc := (← IO.monoMsNow) - t0
  let (r, tSolve) ← solve E.cnf
  let I := E.info
  IO.println s!"\n-- N = {N}: {nv} variables, {E.cnf.clauses.size} clauses; {ans r}; encoding {tEnc} ms, solving {tSolve} ms (the solver's start included)"
  for (f, k) in E.cnf.familyCounts do IO.println s!"  {f}: {k}"
  IO.println s!"  sum: {E.cnf.familyCounts.foldl (fun n (_, k) => n + k) 0}"
  IO.println s!"label fields (bits): sym {I.SB}, idx {I.IB}, rank {I.RB}, esc {N}, W = {I.W}"
  IO.println s!"rigid objects {I.rigid}, ground objects {I.ground}, type-template objects {I.typeRigid}, typing clauses {I.typing}, decomposition pairs {I.pairs}, exclusive pairs skipped {I.exclusiveSkipped}; dead gp {I.gpDead}, dead cl {I.clDead}"
  IO.println s!"objects with a label (each allocated once: {E.allocs.toList.all (·.2 == 1)}):"
  for s in (E.labels.toArray.map fun (o, _) => objName P o).qsort (· < ·) do IO.println s!"  {s}"
  IO.println "groundness candidates kept (6.8), at N = 4:"
  for s in (E.sv.toArray.map fun ((a, c, b), ks) => s!"{b}@{a} of {cn c}: {ks.size}").qsort (· < ·) do IO.println s!"  {s}"
  if let .sat m := r then
    let .ok sk := readSkeleton P E.vars m | throwError "no skeleton"
    IO.println s!"\n-- the model: {sk.size} nodes"
    for n in sk do
      let parent := (List.range n.node).findSome? fun a => (List.range E.vars.A).findSome? fun k =>
        if BLit.eval m E.vars.y[(a, n.node, k)]! then some s!"y({a}, {n.node}, {k})" else none
      IO.println s!"node {n.node}: solves {gn n.goal}, applies {cn n.clause}, parent edge {parent}, introducer {n.intro}"
    IO.println s!"skeleton: {renderSkeleton P sk 0}"
    IO.println "labels in the model (sym|idx|rank|esc) of active nodes' objects, grouped by equal label:"
    let live := E.labels.toArray.filter fun (o, _) => match o with
      | .rigid a s tid _ _ _ => BLit.eval m (if s == .goal then E.vars.gp[a]![tid]! else E.vars.cl[a]![tid]!)
      | .slot a s b => sk.any fun n => n.node == a && (if s == .goal then (P.goalFrame n.goal).contains b
          else (P.clauseFrame n.clause).contains b)
      | _ => true
    let mut groups : Array (String × Array String) := #[]
    for (o, l) in live do
      let key := s!"{bits m (l.extract 0 I.SB)}|{bits m (l.extract I.SB (I.SB + I.IB))}|{bits m (l.extract (I.SB + I.IB) (I.SB + I.IB + I.RB))}|{bits m (l.extract (I.SB + I.IB + I.RB) l.size)}"
      match groups.findIdx? (·.1 == key) with
      | some i => groups := groups.modify i fun (k, os) => (k, os.push (objName P o))
      | none => groups := groups.push (key, #[objName P o])
    for (k, os) in groups.qsort (·.1 < ·.1) do
      IO.println s!"  {k}: {", ".intercalate (os.qsort (· < ·)).toList}"
    IO.println "groundness witnesses true in the model, at used nodes:"
    for n in sk do
      for b in P.clauses[n.clause]!.vars do
        let ks := E.sv[(n.node, n.clause, b)]!
        IO.println s!"  {b}@{n.node}: {(ks.filter fun (_, s, _) => BLit.eval m s).map fun (o, _, _) => objName P o}"
    let t ← decode C E m
    check t
    IO.println s!"decoded term: {← ppExpr t}"
    -- the kernel accepts it at the root goal's type
    addDecl (.thmDecl { name := `EncoderExample.decoded, levelParams := [], type := C.goalType, value := ← instantiateMVars t })
    IO.println "the kernel accepts it"
    -- is the tree forced? every other tree (some cl literal of the model false) leaves no model
    let cur := sk.map fun n => E.vars.cl[n.node]![n.clause]!
    let block := cur.map fun l => match l.neg with | .lit x => x | .const _ => 0
    let (r', _) ← solve { E.cnf with clauses := E.cnf.clauses.push block, nClauses := E.cnf.nClauses + 1 }
    IO.println s!"with another choice of clauses at the nodes: {ans r'}"
  -- which families the answer needs: the CNF without one family (each family is one contiguous run of clauses)
  IO.println "\n-- the answer without one family:"
  let mut start := 0
  for (f, k) in E.cnf.familyCounts do
    let cs := E.cnf.clauses.extract 0 start ++ E.cnf.clauses.extract (start + k) E.cnf.clauses.size
    let (r', _) ← solve { E.cnf with clauses := cs, nClauses := cs.size }
    IO.println s!"  without \"{f}\": {ans r'}"
    start := start + k
  IO.println "\n-- the answer at every N from 1 to 10:"
  for n in [1:11] do
    let t0 ← IO.monoMsNow
    let E := encode P n enc
    if E.info.earlyExit then IO.println s!"  N = {n}: early exit (s(root) = {E.info.rootSize})"; continue
    let k := E.cnf.clauses.size
    let tEnc := (← IO.monoMsNow) - t0
    let (r, tS) ← solve E.cnf
    IO.println s!"  N = {n}: {E.cnf.nVars} variables, {k} clauses, {ans r}, encoding {tEnc} ms, solving {tS} ms"

elab "#encoder_example " s:str t:term : command => liftTermElabM do
  let e ← Term.elabType t
  Term.synthesizeSyntheticMVarsNoPostponing
  report s.getString (← instantiateMVars e)

end EncoderExample

-- the binders are written as in ENCODER.md, for the names in the output
set_option linter.unusedVariables false

#encoder_example "provable: hr : R a"
  ∀ (a b : Nat) (P R : Nat → Prop) (S : Nat → Nat → Prop) (G : Prop)
    (lem : ∀ x y, P x → R y → S x y → G)
    (hp : P (Nat.succ a)) (hr : R a) (hs : ∀ z, S (Nat.succ z) z), G

#encoder_example "not provable: hr : R b"
  ∀ (a b : Nat) (P R : Nat → Prop) (S : Nat → Nat → Prop) (G : Prop)
    (lem : ∀ x y, P x → R y → S x y → G)
    (hp : P (Nat.succ a)) (hr : R b) (hs : ∀ z, S (Nat.succ z) z), G
