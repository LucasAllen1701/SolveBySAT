/-
SolveBySat.CNF: variable allocation, a clause builder with constant folding, and the
bit-vector gadgets (conditional equality, less-than, at-most-one) of SPEC §6.

Port of the `CNF`, `neg`, `bits`, `eq`, `lt` and `amo` helpers of `reference/enc.py`.
Pure: no `Lean.Meta`.
-/
import Std.Data.HashMap
import Std.Data.HashSet

namespace SolveBySat

/-- A literal that may be a known constant. `lit l` is a DIMACS literal (`l ≠ 0`). -/
inductive BLit where
  | const (b : Bool)
  | lit (l : Int)
  deriving BEq, Hashable, Repr, Inhabited

namespace BLit
def tt : BLit := .const true
def ff : BLit := .const false

def neg : BLit → BLit
  | .const b => .const (!b)
  | .lit l => .lit (-l)

def isConst : BLit → Bool
  | .const _ => true
  | .lit _ => false

/-- Value under a model indexed by variable (`model[v]` for `v ≥ 1`). -/
def eval (model : Array Bool) : BLit → Bool
  | .const b => b
  | .lit l => if l > 0 then model[l.toNat]! else !model[(-l).toNat]!
end BLit

/-- `bits x w`: the `w`-bit big-endian representation of `x` as constants. -/
def constBits (x w : Nat) : Array BLit :=
  (Array.range w).map fun i => .const (((x >>> (w - 1 - i)) &&& 1) == 1)

/-- A CNF under construction. Clauses are stored as DIMACS literals. -/
structure CNF where
  nVars : Nat := 0
  clauses : Array (Array Int) := #[]
  /-- The clause family currently being emitted, for size reports (SPEC §7). -/
  fam : String := "misc"
  counts : Std.HashMap String Nat := {}
  /-- Order in which families first received a clause, for stable reports. -/
  famOrder : Array String := #[]
  /-- Count clauses without storing them (milestone 7c, EVAL_PLAN §4.1). Every clause is
  built, folded and counted exactly as otherwise; only the final push is skipped, so
  `clauses` stays empty and `nClauses`/`counts` are those of a full build. -/
  countOnly : Bool := false
  /-- Clauses added so far (equals `clauses.size` unless `countOnly`). -/
  nClauses : Nat := 0

instance : Inhabited CNF := ⟨{}⟩

/-- 10d-fix (M10_PLAN 7.5, decision 3.2): the encoder can be stopped. Its builder monads are generic in a base monad
`m` whose `stopIfAsked` is called every so often (`addClause`, `newVar`, the encoder's loops, `toDimacsT`): it reads a
check and stops the encoding by an exception of `m` if the check says so. It reads nothing of the CNF and writes
nothing, so a run that is not stopped builds the same clauses in the same order. -/
class MonadEncStop (m : Type → Type) where
  stopIfAsked : m Unit

/-- The pure encoder: never stops. -/
instance : MonadEncStop Id := ⟨pure ()⟩

/-- The encoder that can be stopped: the environment is the check (`true`: stop), and `throw ()` stops it. -/
abbrev StopIO := ReaderT (BaseIO Bool) (EIO Unit)

instance : MonadEncStop StopIO where
  stopIfAsked := do
    let chk ← read
    if ← chk then throw ()

/-- Run a `StopIO` action with the check `chk`: `none` when it was stopped. -/
def StopIO.run' {α} (x : StopIO α) (chk : BaseIO Bool) : BaseIO (Option α) := do
  match ← (x.run chk).toBaseIO with
  | .ok a => pure (some a)
  | .error () => pure none

/-- The CNF builder over a base monad `m`. -/
abbrev CnfT (m : Type → Type) := StateT CNF m

abbrev CnfM := CnfT Id

namespace CNF

variable {m : Type → Type} [Monad m] [MonadEncStop m]

def newVar : CnfT m Int := do
  let v ← modifyGet fun s => ((s.nVars + 1 : Nat), { s with nVars := s.nVars + 1 })
  if v % 16384 == 0 then (MonadEncStop.stopIfAsked : m Unit)
  return v

def newLit : CnfT m BLit := return .lit (← newVar)

def newLits (n : Nat) : CnfT m (Array BLit) := do
  let mut out := Array.mkEmpty n
  for _ in [0:n] do out := out.push (← newLit)
  return out

def setFamily (f : String) : CnfT m Unit := modify fun s => { s with fam := f }

/-- Add the disjunction of `ls`, folding constants: a `true` literal or a complementary
pair drops the clause, `false` literals and duplicates are removed. An all-false clause
is kept as the empty clause. -/
def addClause (ls : Array BLit) : CnfT m Unit := do
  let mut out : Array Int := Array.mkEmpty ls.size
  let mut seen : Std.HashSet Int := {}
  for l in ls do
    match l with
    | .const true => return
    | .const false => pure ()
    | .lit x =>
      if seen.contains (-x) then return
      unless seen.contains x do
        seen := seen.insert x
        out := out.push x
  modify fun s =>
    let c := s.counts.getD s.fam 0
    { s with clauses := if s.countOnly then s.clauses else s.clauses.push out
             nClauses := s.nClauses + 1
             counts := s.counts.insert s.fam (c + 1)
             famOrder := if c == 0 && !s.famOrder.contains s.fam then s.famOrder.push s.fam else s.famOrder }
  if (← get).nClauses % 4096 == 0 then (MonadEncStop.stopIfAsked : m Unit)

/-- The dead-literal mechanism of milestone 8 (M8_PLAN 3.3): `l` is false in every model of
the CNF, so assert `¬l` as a unit clause and return the constant `false`. The caller uses the
constant in place of `l` from then on, so every later clause folds it (a clause with `¬l` is
dropped, `l` is removed from a disjunction), and allocation, candidate lists and the pair loop
skip what only a `false` literal would use. Exact: if `F ⊨ ¬l` then `F ≡ F[l := false] ∧ ¬l`. -/
def kill (l : BLit) : CnfT m BLit := do
  addClause #[l.neg]
  return .const false

/-- `cond ⇒ X = Y` bitwise (enc.py `eq`). Two clauses per pair of free bits, one per free
bit against a constant; if two constant bits differ, the single clause `¬cond`. -/
def eqUnder (cond : Array BLit) (X Y : Array BLit) : CnfT m Unit := do
  let nc := cond.map BLit.neg
  for i in [0:min X.size Y.size] do
    match X[i]!, Y[i]! with
    | .const a, .const b =>
      if a != b then addClause nc; return
    | .const a, b => addClause (nc.push (if a then b else b.neg))
    | a, .const b => addClause (nc.push (if b then a else a.neg))
    | a, b =>
      if a != b then
        addClause (nc ++ #[a.neg, b])
        addClause (nc ++ #[a, b.neg])

/-- `cond ⇒ X < Y` as unsigned big-endian bit vectors of equal width (enc.py `lt`).
Chain `t₀ … t_w` with `t_w = false`; assert `t₀` under `cond`; for each bit
`tᵢ ∧ xᵢ ⇒ yᵢ`, `tᵢ ∧ xᵢ ⇒ tᵢ₊₁`, `tᵢ ∧ ¬yᵢ ⇒ tᵢ₊₁`. -/
def ltUnder (cond : Array BLit) (X Y : Array BLit) : CnfT m Unit := do
  let w := X.size
  let t := (← newLits w).push BLit.ff
  addClause ((cond.map BLit.neg).push t[0]!)
  for i in [0:w] do
    addClause #[t[i]!.neg, X[i]!.neg, Y[i]!]
    addClause #[t[i]!.neg, X[i]!.neg, t[i+1]!]
    addClause #[t[i]!.neg, Y[i]!, t[i+1]!]

/-- At most one of `ls`, pairwise encoding (enc.py `amo`). -/
def amoPairwise (ls : Array BLit) : CnfT m Unit := do
  for i in [0:ls.size] do
    for j in [i+1:ls.size] do
      addClause #[ls[i]!.neg, ls[j]!.neg]

/-- At most one of `ls`, ladder (sequential counter) encoding (milestone 6): auxiliaries
`s₁ … s_{n-1}` with `sᵢ` meaning "one of x₁ … xᵢ is true": `xᵢ ⇒ sᵢ`, `sᵢ₋₁ ⇒ sᵢ`,
`xᵢ ⇒ ¬sᵢ₋₁`. 3n − 4 clauses and n − 1 variables instead of n(n − 1)/2 clauses. -/
def amoLadder (ls : Array BLit) : CnfT m Unit := do
  let n := ls.size
  if n ≤ 1 then return
  let sv ← newLits (n - 1)
  for i in [0:n] do
    if i < n - 1 then addClause #[ls[i]!.neg, sv[i]!]
    if i > 0 then
      addClause #[ls[i]!.neg, sv[i-1]!.neg]
      if i < n - 1 then addClause #[sv[i-1]!.neg, sv[i]!]

/-- At most one of `ls`: pairwise, or with `ladder` the ladder encoding for 6 or more
literals (below that the pairwise encoding has no more clauses and no auxiliaries). -/
def amo (ls : Array BLit) (ladder : Bool := false) : CnfT m Unit :=
  if ladder && ls.size ≥ 6 then amoLadder ls else amoPairwise ls

/-- Does `model` (indexed by variable, entry 0 unused) satisfy every clause? -/
def satisfiedBy (F : CNF) (model : Array Bool) : Bool :=
  F.clauses.all fun c => c.any fun l => BLit.eval model (.lit l)

/-- DIMACS text, built in `m` (10d-fix: the stoppable version checks every 4,096 clauses). -/
def toDimacsT (F : CNF) : m String := do
  let mut s := s!"p cnf {F.nVars} {F.clauses.size}\n"
  let mut i := 0
  for c in F.clauses do
    for l in c do
      s := s ++ toString l ++ " "
    s := s ++ "0\n"
    i := i + 1
    if i % 4096 == 0 then MonadEncStop.stopIfAsked
  return s

/-- DIMACS text. -/
def toDimacs (F : CNF) : String := Id.run (toDimacsT F)

/-- The number of clauses, stored or (under `countOnly`) only counted. -/
def numClauses (F : CNF) : Nat := F.nClauses

/-- Clause counts per family, in first-use order. -/
def familyCounts (F : CNF) : Array (String × Nat) :=
  F.famOrder.map fun f => (f, F.counts.getD f 0)

end CNF

/-- Run a builder from the empty CNF. -/
def buildCNF {α} (m : CnfM α) (init : CNF := {}) : α × CNF := (StateT.run m init).run

/-- Run a builder over `m` from the empty CNF. -/
def buildCNFT {m : Type → Type} [Monad m] {α} (x : CnfT m α) (init : CNF := {}) : m (α × CNF) := StateT.run x init

end SolveBySat
