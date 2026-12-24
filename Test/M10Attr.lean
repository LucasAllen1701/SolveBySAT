/-
Milestone 10, 10d-fix-2 (M10_PLAN 7.6.1): the attribute `@[solve_by_sat]`.

1. **Global, local, scoped and removed tags**: a tagged constant is added to every call where the tag is in scope.
2. **`only`**: `solve_by_sat only […]` uses only its list.
3. **The order of H**: the listed constants, then the tagged ones by name, so the CNF is the same whatever the order of
   tagging (the exported problems are compared, `solve_by_sat_export`), and the same as the call that lists them.
4. **Messages**: the summary counts the tagged constants and those the proof used; `verbose` lists them; the pinned call
   lists the constants the proof used, with `only` when tags are in scope, and is re-elaborated here.
5. **A tagged constant the compiler rejects** is left out with a note, and the call goes on.

Run: `lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so Test/M10Attr.lean` — success means no errors.
-/
import SolveBySat
import Test.Pin
import Test.M10Util

pin_option solve_by_sat.iffEq true
pin_option solve_by_sat.rewrite true
pin_option solve_by_sat.eqTrans true
pin_option solve_by_sat.rewriteTrim true
pin_option solve_by_sat.rewriteLiberal false
pin_option solve_by_sat.rewriteMiddle false
pin_option solve_by_sat.cases true
pin_option solve_by_sat.induction false
pin_option solve_by_sat.inductionProofFields false
pin_option solve_by_sat.inductionUsing ""
pin_option solve_by_sat.byCases false
pin_option solve_by_sat.byContra false
pin_option solve_by_sat.maxNodes 10
pin_option solve_by_sat.timeout 30
pin_option solve_by_sat.classical false
pin_option solve_by_sat.feedback false
pin_option solve_by_sat.suggest false

namespace M10Attr

open Lean Elab Command SolveBySat

theorem le_tr {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := Nat.le_trans h₁ h₂
theorem le_rf (a : Nat) : a ≤ a := Nat.le_refl a

/-! ### 1. Scope -/

-- without a tag, no proof
/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (maxNodes := 6)

-- local: to the end of the section
section
attribute [local solve_by_sat] le_tr

example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (maxNodes := 6)

-- removed
section
attribute [-solve_by_sat] le_tr

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (maxNodes := 6)
end

-- the removal ended with its section
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (maxNodes := 6)

-- `only`
/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat only (maxNodes := 6)

example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat only [le_tr] (maxNodes := 6)
end

-- out of the section, the local tag is gone
/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (maxNodes := 6)

-- scoped: where the namespace is open
namespace Tags
@[scoped solve_by_sat] theorem le_tr' {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := Nat.le_trans h₁ h₂
end Tags

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (maxNodes := 6)

open Tags in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (maxNodes := 6)

-- global: from here to the end of the file (and in every file that imports it)
@[solve_by_sat] theorem le_tr_g {a b c : Nat} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := Nat.le_trans h₁ h₂

example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (maxNodes := 6)

attribute [-solve_by_sat] le_tr_g

/-- error: solve_by_sat: no proof with at most 6 nodes exists in the class -/
#guard_msgs in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (maxNodes := 6)

/-! ### 3. The order of H: the CNF is the same whatever the order of tagging -/

/-- The clause lines of an exported problem (after its `p cnf` line), and its `c lemmas` line. -/
def clausesOf (path : String) : IO (String × String) := do
  let t ← IO.FS.readFile path
  let ls := t.splitOn "\n"
  let lemmas := (ls.find? (·.startsWith "c lemmas")).getD ""
  return ("\n".intercalate (ls.dropWhile (!·.startsWith "p cnf")), lemmas)

#eval IO.FS.createDirAll ".lake/m10fix2"

section
attribute [local solve_by_sat] le_tr
attribute [local solve_by_sat] le_rf
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat_export ".lake/m10fix2/order_ab.cnf" (nodes := 4)
  exact Nat.le_trans h1 h2
end

section
attribute [local solve_by_sat] le_rf
attribute [local solve_by_sat] le_tr
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat_export ".lake/m10fix2/order_ba.cnf" (nodes := 4)
  exact Nat.le_trans h1 h2
end

-- the same constants listed, in the order the tags give them (by name)
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat_export ".lake/m10fix2/order_list.cnf" [le_rf, le_tr] (nodes := 4)
  exact Nat.le_trans h1 h2

/--
info: tagged in either order: the same clauses: true
listed: the same clauses: true
c lemmas M10Attr.le_rf, M10Attr.le_tr
-/
#guard_msgs in
#eval show IO Unit from do
  let (a, la) ← clausesOf ".lake/m10fix2/order_ab.cnf"
  let (b, lb) ← clausesOf ".lake/m10fix2/order_ba.cnf"
  let (c, _) ← clausesOf ".lake/m10fix2/order_list.cnf"
  IO.println s!"tagged in either order: the same clauses: {a == b && la == lb}"
  IO.println s!"listed: the same clauses: {a == c}"
  IO.println la

/-! ### 4. Messages, and the pinned call -/

section
attribute [local solve_by_sat] le_tr le_rf

/--
info: Try these:
  [apply] solve_by_sat only [M10Attr.le_tr] (nodes := 3)
  [apply] exact le_tr h1 h2
-/
#guard_msgs in
set_option solve_by_sat.suggest true in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (maxNodes := 6)

-- the pinned call, pasted, with the tags still in scope
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat only [M10Attr.le_tr] (nodes := 3)

-- the summary counts the tagged constants, and those the proof used
/--
info: solve_by_sat: summary (N search up to maxNodes = 6, time limit 30 s):
  compiled in _ s: 4 goal positions, 5 clauses
  N = 1: 70 variables, 257 clauses, _ s, no proof
  N = 2: 208 variables, 1.0k clauses, _ s, no proof
  N = 3: 429 variables, 3.1k clauses, _ s, proof with 3 nodes
  the proof is minimal: no proof with fewer than 3 nodes exists in the class
  tagged constants (@[solve_by_sat]): 2 in the call, 1 used by the proof
  total _ s
-/
#guard_msgs in
#norm_msgs in
set_option solve_by_sat.feedback true in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (maxNodes := 6)

-- `verbose` lists them
/--
info: solve_by_sat: tagged constants (@[solve_by_sat]) in this call: M10Attr.le_rf, M10Attr.le_tr
---
info: solve_by_sat: cases: elimination clauses False.elim 1; 0 case positions
---
error: solve_by_sat: no proof with at most 1 nodes exists in the class
-/
#guard_msgs in
set_option solve_by_sat.verbose true in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (nodes := 1)
end

-- without tags in scope, no `only`
/--
info: Try these:
  [apply] solve_by_sat [M10Attr.le_tr] (nodes := 3)
  [apply] exact le_tr h1 h2
-/
#guard_msgs in
set_option solve_by_sat.suggest true in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat [le_tr, le_rf] (maxNodes := 6)

/-! ### 5. A tagged constant the compiler rejects -/

section
attribute [local solve_by_sat] Nat le_tr

/--
info: solve_by_sat: the tagged constant Nat is left out:
solve_by_sat: Nat is a type former (its result type is a Sort), neither a proof nor a data constant
-/
#guard_msgs in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat (maxNodes := 6)

-- the same constant listed is an error, as before
/-- error: solve_by_sat: Nat is a type former (its result type is a Sort), neither a proof nor a data constant -/
#guard_msgs in
example (x y z : Nat) (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  solve_by_sat only [Nat, le_tr] (maxNodes := 6)
end

end M10Attr
