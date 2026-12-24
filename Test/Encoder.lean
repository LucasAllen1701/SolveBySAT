/-
10e-1 step 4 (M10_PLAN 7.9): ENCODER.md's worked example (its section 12), compiled.

The two examples of section 12, verbatim (checked at the end against ENCODER.md itself): the first is proved with
`(nodes := 4)`, the second fails with the no-proof message. Then each without `(nodes := 4)`: the first is proved at
N = 4 and minimal, the second has no proof up to `maxNodes` (10). The numbers of ENCODER.md 12.6 are the summaries' at
N = 4 here, and `eval/m10/encoder/example.txt`'s in full (`eval/m10/encoder/Example.lean`).

Run compiled, as `run_all.sh` does, or `lake lean Test/Encoder.lean`; success means no errors.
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
pin_option solve_by_sat.feedback true
pin_option solve_by_sat.suggest false

-- the first example's `b` is not used in its proof
set_option linter.unusedVariables false

namespace EncoderTest

/-! ### 1. The two examples, verbatim -/

/--
info: solve_by_sat: summary (N = 4 given, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 4: 999 variables, 5.1k clauses, _ s, proof with 4 nodes
  N = 4 was given: the proof is not minimised
  total _ s
-/
#guard_msgs in
#norm_msgs in
-- provable: x = succ a, y = a, z = a
example (a b : Nat) (P R : Nat → Prop) (S : Nat → Nat → Prop) (G : Prop)
    (lem : ∀ x y, P x → R y → S x y → G)
    (hp : P (Nat.succ a)) (hr : R a) (hs : ∀ z, S (Nat.succ z) z) : G := by
  solve_by_sat (nodes := 4) (rewrite := false) (cases := false)

/--
error: solve_by_sat: no proof with at most 4 nodes exists in the class
solve_by_sat: summary (N = 4 given, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N = 4: 1.0k variables, 5.1k clauses, _ s, no proof
  total _ s
-/
#guard_msgs in
#norm_msgs in
-- not provable: hr says R b, so z = a and z = b
example (a b : Nat) (P R : Nat → Prop) (S : Nat → Nat → Prop) (G : Prop)
    (lem : ∀ x y, P x → R y → S x y → G)
    (hp : P (Nat.succ a)) (hr : R b) (hs : ∀ z, S (Nat.succ z) z) : G := by
  solve_by_sat (nodes := 4) (rewrite := false) (cases := false)   -- fails

/-! ### 2. Without `(nodes := 4)` -/

/--
info: solve_by_sat: summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N < 4: no proof (node bounds: every proof has at least 4 nodes)
  N = 4: 999 variables, 5.1k clauses, _ s, proof with 4 nodes
  the proof is minimal: no proof with fewer than 4 nodes exists in the class
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (a b : Nat) (P R : Nat → Prop) (S : Nat → Nat → Prop) (G : Prop)
    (lem : ∀ x y, P x → R y → S x y → G)
    (hp : P (Nat.succ a)) (hr : R a) (hs : ∀ z, S (Nat.succ z) z) : G := by
  solve_by_sat (rewrite := false) (cases := false)

/--
error: solve_by_sat: no proof with at most 10 nodes exists in the class
solve_by_sat: summary (N search up to maxNodes = 10, time limit 30 s):
  compiled in _ s: 4 goal positions, 4 clauses
  N < 4: no proof (node bounds: every proof has at least 4 nodes)
  N = 4: 1.0k variables, 5.1k clauses, _ s, no proof
  N = 5: 1.8k variables, 11.0k clauses, _ s, no proof
  N = 6: 2.6k variables, 19.0k clauses, _ s, no proof
  N = 7: 3.8k variables, 31.2k clauses, _ s, no proof
  N = 8: 5.0k variables, 45.4k clauses, _ s, no proof
  N = 9: 6.7k variables, 65.8k clauses, _ s, no proof
  N = 10: 8.4k variables, 87.7k clauses, _ s, no proof
  total _ s
-/
#guard_msgs in
#norm_msgs in
example (a b : Nat) (P R : Nat → Prop) (S : Nat → Nat → Prop) (G : Prop)
    (lem : ∀ x y, P x → R y → S x y → G)
    (hp : P (Nat.succ a)) (hr : R b) (hs : ∀ z, S (Nat.succ z) z) : G := by
  solve_by_sat (rewrite := false) (cases := false)

/-! ### 3. The examples above are ENCODER.md's -/

/-- info: verbatim: 2 of 2 -/
#guard_msgs in
#eval show IO Unit from do
  let doc ← IO.FS.readFile "ENCODER.md"
  let test ← IO.FS.readFile "Test/Encoder.lean"
  -- the ```lean block of section 12, its two examples separated by a blank line
  let sec := ((doc.splitOn "\n## 12. ").getD 1 "").splitOn "\n## 13. " |>.headD ""
  let block := (((sec.splitOn "```lean\n").getD 1 "").splitOn "```").headD ""
  let exs := (block.splitOn "\n\n").filter (!·.isEmpty)
  IO.println s!"verbatim: {(exs.filter fun e => (test.splitOn e.trimAsciiEnd.toString).length > 1).length} of {exs.length}"

end EncoderTest
