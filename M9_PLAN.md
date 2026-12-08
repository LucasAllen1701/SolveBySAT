# Solve By SAT: milestone 9 plan (rewriting first, then cases and induction)

Lucas Allen · 27 November 2026

**Status: milestone 9 is complete (sections 2 to 5, amendments 6.1 to 6.15). `iffEq`, `rewrite` and `cases` are on by default; `induction`, `byCases` and `byContra` are options. The data is archived on tag `m9-data`, and the code and reports are merged into `main` (6.15). Milestone 10, the last, follows.** The design is `M9_DESIGN.md` in the claude.ai project, revised on 27 November 2026 after milestone 8; this plan follows it and records the owner's decisions on it.

## 1. Aims, stages and rules

Milestone 9 lets `solve_by_sat` mimic `rw`, `cases` and `induction` where the motive is forced or chosen from finitely many candidates (M9_DESIGN sections 1 to 3). Rewriting comes first, because it reaches the most goals (SPEC 9.5, 9.6).

| Stage | Work |
| --- | --- |
| 9a-1 | `↔` as equations: an option `iffEq` (section 2) |
| 9a-2 | Equality rules in the tactic, made per use and selected on rewriting paths: an option `rewrite` (section 3) |
| 9a-3 | Evaluation of 9a, pre-registered (section 4) |
| 9b, 9c, 9d | Family 1, family 2, and route 3B only if needed; planned after 9a-3 |

**Owner decisions** (27 November 2026, on M9_DESIGN section 10):

1. **Rules are made per use** (M9_DESIGN 6.4). Each rule takes the types, instances and universe levels of an actual occurrence of its symbol, rather than being generic over them.
2. **Strict selection** (M9_DESIGN 6.5). Only the strict variant is built; the liberal variant is counted, not built.
3. **`Eq.trans` is in** the `rewrite` option by default, with a switch `eqTrans` to leave it out.
4. **Every milestone 9 option is off by default.** Defaults are reconsidered after 9a-3.

**Rules carried over from milestone 8.**

- **Off-switch.** With every milestone 9 option off, the DIMACS output is byte-identical to milestone 8's (`main` at `c3086d1`) on the 54 encodings of `eval/m8b/dimacs_md5.txt`. The differential suites and the Lean suite give identical answers.
- **The proof class grows by exactly the generated clauses,** which are a deterministic function of the goal, H and the options. `verbose` lists them.
- **A decoder failure on a satisfiable CNF is a bug.** Every motive is checked statically, at compile time.
- **Node bounds and exclusive pairs stay on.** New clauses must respect them, and the bounds model check (`checkBounds`) runs on every decoded proof in the Lean suite.
- **Pre-registration.** Inputs, seeds, samples and limits are fixed before any run, and changed only by an amendment with its reason.
- **Branch.** The work runs on a branch `m9` made from `main`. At the end of the milestone the code and reports go to `main` and the bulk data stays on a tag, as for milestones 7 and 8.

## 2. 9a-1: `↔` as equations (M9_DESIGN 6.3)

### 2.1 What is built

- **Option.** `solve_by_sat.iffEq` (default false), also `(iffEq := true)` in the tactic call.
- **Compilation.** Every clause with an `↔` head, on any split path, gets two more split paths:
  - head `L = R`, an `Eq` atom at type `Prop`, with recipe `propext` applied to the path's proof;
  - head `R = L`, with recipe `Eq.symm` of that.

  This covers global clauses from H, local hypotheses, and split paths nested in `∧` or `↔` heads. Each new path has fresh binder names and its own copies of the premise goal positions, as SPEC 4.2 requires of every split path.
- **Templates.** `L` and `R` are compiled as term templates (SPEC 4.5). A path whose `L` or `R` cannot be compiled, for example because it contains a proof-dependent binder, is dropped and reported, as other split paths are.
- **Decoder.** The two recipes are built with `propext` and `Eq.symm`, checked against the toolchain's names.

### 2.2 Tests and checks

- **Off-switch** as in section 1.
- **Lean tests**, each with its minimality check:
  - `(¬ a ≤ b) = (b < a)` for `a b : Nat`, from `Nat.not_le`: 1 node;
  - the same with the sides swapped, `(b < a) = (¬ a ≤ b)`: 1 node, through the `R = L` path;
  - a local hypothesis: `(h : A ↔ B) : A = B`, and `B = A`: 1 node each;
  - a nested path: `(h : C ∧ (A ↔ B)) : A = B`: 1 node;
  - a quantified lemma: `(h : ∀ x : Nat, P x ↔ Q x) : P 0 = Q 0`: 1 node;
  - with `iffEq` off, each of these must fail with the no-proof message.
- **Mutation check.** With the decoder's two recipes swapped, the tests must fail with a decoder or kernel error, not with a proof.
- **The 8a count.** For the 200 specs of `eval/m8a/specs.jsonl` (on tag `m8-data`), with milestone 7's H (`specs_full.jsonl`) and `iffEq` on:
  - the `propext` paths generated from H constants must number exactly twice 8a's `probe_propext` for each goal: 158 over the 200 specs;
  - paths from local hypotheses are counted separately.
- **The 8a proofs.** The 8 goals whose 8a proof used only a `propext` equation, run with milestone 7's spec and `iffEq` on, must be proved at these N:

  | goal | N in 8a | N expected |
  | --- | --- | --- |
  | `B/Std.DTreeMap.Raw.mem_of_mem_union_of_not_mem_left/5` | 1 | 1 |
  | `B/BitVec.not_self_ne/2` | 1 | 1 |
  | `B/Std.TreeMap.inter_equiv_empty_comm/14` | 2 | 1 |
  | `B/Std.DHashMap.getKey?_eq_some_getKeyD/3` | 2 | 1 |
  | `B/String.Slice.Pos.next_eq_iff/21` | 3 | 3 |
  | `B/UInt64.lt_add_one/7` | 1 | 1 |
  | `B/UInt64.toUInt8_le/11` | 1 | 1 |
  | `B/Std.TreeMap.inter_equiv_empty_comm/13` | 2 | 1 |

  In 8a, the three proofs at N = 2 used `Eq.symm` on the `L = R` equation; the `R = L` path saves that node. Any other N stops the work until it is explained.

### 2.3 Accepted when

All of 2.2 passes, the full suite passes with `iffEq` off and on, and the counts and N match.

## 3. 9a-2: equality rules made per use (M9_DESIGN 6.4 to 6.6)

### 3.1 What is built

- **Option.** `solve_by_sat.rewrite` (default false), with `solve_by_sat.eqTrans` (default true, meaningful only with `rewrite`) and `rewriteSymbols` (default: automatic).
- **Rules.** Substitution and congruence at eligible positions, and `Eq.refl`, `Eq.symm` and `Eq.trans` as built-in clauses unless H already has them. The proof terms are built by the decoder with `congrArg` and `Eq.mpr`. No declarations are added.
- **Eligible positions** as in M8_PLAN amendment 4.1, decision 3, and M9_DESIGN 6.4.
- **Per use.** A rule is generated per (symbol, position, context), with the context taken from an occurrence in the forest. Its context is ground, over the root's eigenvariables (a clause local to the root), or over an H clause's variables (polymorphic in those alone). Contexts are compared after `Level.normalize`.
- **Selection.** The strict rule of M9_DESIGN 6.5. Sources are the equation heads of H, of local hypotheses and, with `iffEq`, of the `propext` paths. Terms of interest are the targets' argument templates and the sources' sides. Rules go on the spines down to rigid occurrences of source symbols.
- **Static motive check.** Each rule's motive is built with placeholders and type-checked once at compile time. A rule that fails is dropped and reported.

### 3.2 Tests

- **Off-switch** as in section 1.
- **Lean tests,** each with its minimality check:
  - `Q (¬ a ≤ b) → Q (b < a)` for `Q : Prop → Prop`, from `Nat.not_le`, with `iffEq` and `rewrite`: a substitution at a Prop position;
  - a congruence: `Nat.succ (a + 0) = Nat.succ a` from `Nat.add_zero`, with `rewrite`;
  - a two-step chain that needs `Eq.trans`, and the same with `eqTrans := false`, which must fail;
  - a goal over the root's type parameters, `∀ {α} [Add α] (x y : α), x = y → x + x = y + x`, with `rewrite`: a rule local to the root;
  - with `rewrite` off, each must fail with the no-proof message.
- **Differentials.** Forest generators that add rules made by the same generation code, against `Reference`, with 0 mismatches. Rules are ordinary clauses, so the reference prover needs no change.
- **Mutation checks:**
  - a rule at an ineligible position must be caught by the static motive check;
  - a rule whose context is replaced by a different one must be caught, by the kernel or by a differential mismatch;
  - dropping selection, so that every eligible (symbol, position, context) gets a rule, must change no answer in the suite, only sizes.
- **The 8a proofs' rules.** For each of the 11 rewriting proofs of 8a that used a substitution or congruence rule, check whether the strict selection generates a rule with the same symbol and position. Report each that it does not, with the reason.

### 3.3 Measurement, before 9a-3

- **The 400 points** of M8_PLAN 4.3, at N = 5 and N = 10, with node bounds and exclusive pairs on, in four settings:
  - without rules: milestone 8's counts;
  - with 8a's rules given as lemmas: 8c-1's counts;
  - with `iffEq` and `rewrite`;
  - the same with `eqTrans := false`.
- **Recorded per point:**
  - the clause counts per family, recounted with milestone 8's diagnostics, extended to the new clauses;
  - the rules generated, by kind and by context row (ground, root, H variables);
  - the number of rules the liberal variant would generate;
  - the share of level symbols in decomposition.
- **The report** states facts, and reading it is for the claude.ai project. It is not a stop rule.

### 3.4 Accepted when

All of 3.2 passes, every rule of the corpus goals passes the static motive check or is reported, and the measurement of 3.3 is complete.

## 4. 9a-3: evaluation (pre-registered)

### 4.1 Groups

1. **The 8a specs.** The 200 specs of `eval/m8a/specs.jsonl` (on tag `m8-data`), with milestone 7's H in place of the probe's rules, and `iffEq` and `rewrite` on. They are compared with 8c-1's rerun of the same specs (`eval/m8c1/rerun/`, on `m8-data`).
2. **A fresh sample.** The population is the 1,468 E5 rewriting-only goals of `eval/m8a/inputs/population.jsonl` (on `m8-data`, md5 `69230cf475e193ded9bc224bba49832f`), less the 150 that 8a used: 846 in Tier B and 472 in Tier A. Take 100 Tier B and 50 Tier A goals.
3. **Fresh controls.** The main-run goals proved in milestone 7 (`eval/final/results.jsonl` on tag `m7-data`, md5 `944cc58e53ee2b4ce17ee1e83d29bab1`), less 8a's 50 controls (`eval/m8a/inputs/scaling_goals.jsonl`) and 8d's 50 proved controls (`eval/m8d/sample.tsv`): 878 goals. Take 50.

### 4.2 Ranking and sample file

- **Ranking.** Rank each group's keys by the SHA-256 hex digest of `"90301:<key>"`, ascending, ties broken by the key, and take the first ones.
- **The sample file.** `eval/m9a3/sample.tsv` has one line per run of groups 2 and 3, `<group>\t<key>`, with the groups `rewrite_B`, `rewrite_A` and `control` in that order and rank order within each. It ends with a newline.
  - Its md5 must be `b311e0be3034d3e1f139135cebbb9c76`.
  - The first keys are `main:B/Int8.ofNat_bitVecToNat/4`, `main:A/Array.elem_eq_contains` and `main:B/Or.resolve_left/2`.
  - Group 1 is identified by 8a's spec file.

### 4.3 Runs

- **Specs.** Each run uses milestone 7's spec (H and tier) with the baselines off, and `iffEq` and `rewrite` on, with `eqTrans` at its default.
- **Settings.** The N loop from 1 to 10, with milestone 7's limits: solver 20 s per call, N loop 120 s, watchdog 300 s, a 2.5 GB cgroup cap, and P = 1. Node bounds and exclusive pairs are on.
- **Records.** For each run, record:
  - the outcome, the N found, the per-N record and the time;
  - the rules used in the proof;
  - the rules generated, by kind and context row;
  - the `countOnly` counts per family at N = 5 and at the run's last N, each in its own capped process.

### 4.4 Stop rules

- A decoder failure on a satisfiable CNF.
- **A lost proof.** The run ends within every limit without a proof at or below its earlier N, for:
  - a group 1 goal whose 8c-1 proof used none of the probe's rules, against 8c-1's N;
  - a group 3 goal, against milestone 7's N.

  Their earlier proofs are still in the class, and adding clauses cannot remove a proof.
- **Groups 2 and 3: an exactness failure.** A proof that uses no generated rule or `propext` path, at an N where milestone 7's answer was UNSAT.

A goal that 8c-1 proved with one of the probe's rules and that 9a-3 does not prove is not a stop. It is listed and explained: either the selection left a rule out, or the rule's context differs.

### 4.5 Pilot and projection

- **Pilot.** Run the 5 highest-ranked goals of each fresh group, and 10 of group 1 taken in 8a's rank order.
- **Projection.** Project the time of all 400 runs from the pilot.
- **Approval.** If the projection exceeds about 24 hours, propose smaller groups and wait. Otherwise continue.

### 4.6 Report

`eval/m9a3/report.py` writes `eval/m9a3/EVAL9A.md` from the data files alone, and it must regenerate byte-identically. It covers:

- outcomes per group, and the transitions from 8c-1's or milestone 7's outcomes;
- proved at N;
- the rules used, by kind and context row;
- the CNF sizes against 8c-1's for group 1;
- the list and explanations of 4.4.

It states facts.

## 5. 9b: family 1, the motive is the current goal (M9_DESIGN section 4)

Planned on 30 November 2026, with the owner's decisions of amendment 6.4.

### 5.1 What is built

- **Option.** `solve_by_sat.cases` (default false), also `(cases := true)` in the tactic call, in the same style as the others.
- **Rules.** Each is an **elimination clause**: it has no head, and it applies at any proposition position, never at a data position.
  - **`Or.elim`.** One per clause c whose head, on any split path, is `A ∨ B`. The clause c can be a global clause, a local hypothesis or a split path. The elimination clause has c's premises, then two **case children**:
    - case 1 solves the current goal with a new local hypothesis `A`;
    - case 2 solves it with `B`.
  - **`Exists.elim`.** The same for a head `∃ x, A`, with one case child. It introduces a fresh eigenvariable `x` and the local hypothesis `A`.
  - **`False.elim`.** One clause with one ordinary premise, the goal position `False`.
- **Case hypotheses.** They are compiled like local hypotheses, with split paths, and with `propext` paths when `iffEq` is on.
  - With `rewrite` on, their equation heads are sources, and their targets are terms of interest, as for any local hypothesis (M9_DESIGN 6.5).
  - Their frame is the elimination clause's frame, plus `x` for `Exists.elim`.
  - A case hypothesis that does not compile as a clause is left out, as context hypotheses are (SPEC 2.1). The case child can still prove the goal without it.
- **Resume, not copies (decision 1 of 6.4).** A case child β of a node α resumes α's goal position: `cl(α, e) ∧ y(α, β, k) ∧ gp(α, g) ⇒ gp(β, g)` for each case index k. Then:
  - β's goal slots for g's goal frame are linked to α's under the same condition;
  - β gets no new eigenvariable codes for `eig(g)`: SPEC 6.7's eigenvariable constraint holds only at nodes that enter their goal position;
  - a node's `u` names a node that entered its goal position, so a local clause of g has exactly one introducer;
  - built-in rules of g stay usable at a resuming node.
- **Generic over the goal (decision 2 of 6.4).** An elimination clause is made once, not once per goal position. Its case children are conditioned on `gp(α, g)` for each proposition position g.
- **The frame of the case children.** The parent link copies the elimination clause's frame into β's goal slots. Those static variables are distinct from g's, so the two do not clash. A case hypothesis's introducer link reads them there.
  - For `Exists.elim`, β gives `x` its own eigenvariable code. The existing scope and escape constraints (SPEC 6.7) then keep `x` out of the resumed goal and out of everything outside β's subtree.
- **Locality of case hypotheses.** They are local to (elimination clause, case index). A node δ uses one only through `u(δ, β)`, with β a case child of that index of a node applying that clause, and β an ancestor of δ or δ itself.
- **Node bounds (SPEC 6.10.1)** are extended soundly to elimination clauses, which match every proposition position. For the size bound, a case child counts at least 1 node. For the depth bound, a case hypothesis counts the depth of its case child. Weak bounds for these clauses are acceptable. The argument is written in NOTES.md and checked on models, as in milestone 8.
- **Decoder.** It builds:
  - `Or.elim h (fun a => p₁) (fun b => p₂)`;
  - `Exists.elim h (fun x a => p)`;
  - `False.elim p`.

  The motive is the current target at replay. The case bodies are replayed under the new local hypotheses. Check every name against the toolchain.
- **Proposition-variable disjunctions.** An `A ∨ B` or `∃ x, A` whose components are proposition variables still gets its elimination clause. Its case hypotheses do not compile, so they are left out.

**Why these choices lose no proof and do not grow the CNF.**

- **The proof class.** Resume and copies encode the same proofs. A case child proves the same goal, with the same frame and the same extra hypotheses, either way. So do a generic elimination clause and one made per goal position.
- **The test of no loss** is the reference prover. It implements the rules at the level of the proof class, independently of the encoding, and the differential suites compare it with the encoder (5.2).
- **Size.**
  - Copies would add one goal position per (elimination clause, case, goal position) and nest when case splits nest. Resume adds none.
  - Per-goal clauses would multiply the elimination clauses, and with them matching, at-most-one and links, by the number of goal positions. The generic clause's resume links grow with that number only once per case.
  - 5.4 measures the clauses 9b adds, per family, so that this estimate is checked.

### 5.2 Tests

- **Off-switch.** With `cases` off and every other milestone 9 option at its value in the run:
  - the 54 encodings;
  - with `rewrite` on, 9a-4's CNFs for its 20 off-switch specs;

  each byte-identical.
- **Lean tests** in `Test/M9Lean.lean`, each at its minimal N with its minimality check, and each failing with the no-proof message when `cases` is off:
  - `A ∨ B → B ∨ A`;
  - `(∃ x, P x ∧ Q x) → ∃ x, P x`;
  - `A → ¬A → B`;
  - a nested case split, `(A ∨ B) ∨ C → C ∨ B ∨ A`;
  - a disjunction from a lemma in H: `Nat.le_total`, with a goal that needs both cases;
  - a disjunction on a split path: `(h : D ∧ (A ∨ B))`;
  - one with `rewrite`: an `∃` hypothesis whose case hypothesis is an equation used to rewrite.
- **Escape.** `∀ y, (∃ x, P x) → P y` must give no proof at any N up to 6.
- **Differentials.** Extend `Reference.lean` with the three rules, at the level of the proof class (SPEC 2.2, extended in NOTES.md). Add forest generators with `∨` and `∃` heads, global and local, and `False`.
  - Use every N up to 5, with 0 mismatches.
  - Report how many proofs use an elimination clause, and how many nest two.
- **Mutation checks.** Each must give mismatches or a decoder rejection, and never a proof that the kernel accepts:
  - resume links dropped;
  - the eigenvariable constraint made unconditional;
  - `x`'s eigenvariable code dropped;
  - `u` allowed to name a resuming node.
- **The Lean suite with `cases` on,** with the model check (`checkBounds`):
  - no proof lost;
  - every proof at the same least N or lower;
  - a test whose expected failure becomes a proof is recorded, and its expectation is not changed.

### 5.3 A benchmark of mathematical proofs

The owner's aim is the proofs mathematicians write (M9_DESIGN section 1). Lean core's proofs rarely use these moves: E5 found 4 goals blocked by family 1 alone. So 9b adds a hand-written benchmark, `Test/MathBench.lean`. It is written and committed, with its md5 recorded, **before any 9b code**, so that it is not fitted to the implementation.

- **Size and areas.** 40 goals in core Lean and `Std`, without Mathlib, in five areas, 8 each:
  - propositional and first-order logic: case splits, destructuring, ex falso, negation;
  - orders on `Nat` and `Int` with listed lemmas (`Nat.le_total`, `Nat.lt_or_ge`, `Nat.le_antisymm`, …);
  - divisibility and parity stated with explicit `∃`, with listed lemmas;
  - sets as predicates `α → Prop`: union, intersection and subset, as definitions written out in the statement;
  - lists, with `List.mem_append`, `List.mem_cons` and similar lemmas, used through `↔`.
- **Each goal has:**
  - an ordinary Lean proof by `intro`, `rcases`/`obtain`, `exact`, `apply`, `constructor` and `rw`, which must compile;
  - its H, the lemmas that proof uses;
  - a label: whether it needs `cases`, `rewrite`, both or neither.
- **No outcomes are pre-registered**, only the set. N is at most 10.

### 5.4 Evaluation (pre-registered)

- **Group B: the benchmark.** Its 40 goals in four settings:
  - every milestone 9 option off;
  - `cases`;
  - `iffEq`, `rewrite`;
  - `cases`, `iffEq`, `rewrite`.
- **Group F: corpus goals with family 1 obstacles.** The main-run goals, accepted by the compiler and not proved in milestone 7, whose E5 obstacles all lie in families 3A and 1, with at least one in family 1.
  - Claude Code computes the population with E5's own classification code (on `m7-data`) and records its size per tier.
  - The sample is up to 100 per tier, ranked by the SHA-256 of `"90401:<key>"`, all of them if fewer.
  - Settings: `cases`, `iffEq`, `rewrite`.
- **Group R: the regression.** 9a-4's 400 specs, with `cases` added to 9a-4's settings.
- **Limits.** Milestone 7's, with node bounds and exclusive pairs on, `rewriteTrim` at its default, and N from 1 to 10.
- **Stop rules:**
  - a decoder failure;
  - **group R:** a goal that 9a-4 proved, not proved at or below 9a-4's N although the run gave an answer at that N. Adding clauses cannot remove a proof; 9a-4's rule (amendment 6.3) applies;
  - **group F:** a proof that uses no elimination clause, generated rule or `propext` path, at an N where milestone 7's answer was UNSAT.
- **Sizes.** `countOnly` counts per family at N = 5 for every run of groups R and F, with and without `cases`, so that the clauses 9b adds are measured family by family.
- **Pilot and projection** as in 9a-3: if the projection exceeds about 24 hours, propose smaller groups and wait.
- **Report.** `eval/m9b/EVAL9B.md`, from the data files alone, with a data guard, regenerating byte-identically. It covers:
  - outcomes per group and setting;
  - proved at N;
  - the rules used, by kind, elimination clauses included;
  - the benchmark goal by goal, with its label;
  - the clauses added per family;
  - group R against 9a-4.

  It states facts.

### 5.5 Accepted when

All of 5.2 passes, the benchmark is committed before the code, and the evaluation of 5.4 is complete with no stop.

### 5.6 Later stages

- **9b-2:** `byContradiction` and `byCases` (M9_DESIGN 4.1). They are classical and more expensive, and are planned after 9b's results, which show where they would help.
- **9c:** family 2 (M9_DESIGN section 5). Its re-entry edges must keep the node-bounds argument valid, checked on models.
- **Selection breadth:** the typed middle variant, with its two named targets (amendment 6.3).
- **9d:** route 3B, only if the evaluations show that the node cost of rewriting blocks proofs.

## 6. Amendments

### 6.1 After 9a-1 (28 November 2026)

**9a-1 record.** NOTES.md ("9a-1: ↔ as equations") and `eval/m9a1/CHECKS.md` have the details. The stage was checked independently: M9_PLAN.md's md5 is as given, the count recomputes from `eval/m9a1/count.jsonl` against 8a's `rules.jsonl`, the 8 runs are proved at the expected N with `iffEq` on, and every milestone 8 `report.py` stops with the guard message on `m9`.

- **The count.** 158 `propext` paths come from constants of H over the 200 specs. That is twice 8a's count for every spec, not only in total. 4 more come from local hypotheses, all in one goal. No path was dropped, and no constant's acceptance changed.
- **The 8 proofs** are at the expected N. The three that 8a proved at N = 2 are proved at N = 1, through the `R = L` path.
- **The off-switch** gives 54 of 54 identical encodings. The Lean suite passes with `iffEq` off and on, with the same decoded proofs per file.

**Decisions.**

1. **M8Probe's guards.** With `iffEq` on, P4's minimal N falls from 4 to 3, because the `R = L` path saves a node. P3's and P4's exact guards are pinned to `iffEq` off, their setting in 8a, and twins check them with `iffEq` on. This is accepted, as 8c-1's pinning was. No expectation was weakened.
2. **Syntax.** The tactic takes `(nodes := N)` and then `(iffEq := b)`, in a fixed order. 9a-2's arguments follow them in the same way.

**Clarifications for 9a-2.** These amend section 3.

1. **The equality core is made per use.** The `rewrite` option's `Eq.refl`, `Eq.symm` and `Eq.trans` are not polymorphic built-ins. They are instantiated, like the other rules, at each type at which an equation occurs in the forest after rule generation:
   - the heads of the sources;
   - the `t = s` premises and congruence heads of the generated rules;
   - the targets.

   The type is fixed as it occurs (ground, the root's eigenvariables, or an H clause's variables). Constants that H already contains, such as a polymorphic `Eq.symm`, are left as they are.
2. **Atoms with an eigenvariable head.** An atom such as `Q x`, whose head is an eigenvariable (symbol `app`, SPEC 4.5), takes substitution rules like any predicate. The head variable is part of the rule's context, so for a root eigenvariable the rule is local to the root.
3. **Positions** are numbered as in 8a: every argument, from 0, as in `_probe.HAdd.hAdd.congr.«4»`. The check of the 11 proofs in 3.2 then compares like with like.
4. **The selection mutation in 3.2.** Dropping selection only adds rules, so it can only add proofs. The check is that no proof found with selection is lost. A test whose expected failure becomes a proof is listed, not counted as a failure of the check. This replaces "must change no answer in the suite, only sizes".
5. **The measurement of 3.3.** The settings with 8a's rules use 8c-1's recorded counts (`eval/m8c1/sizes_N5/` and `sizes_N10/`, on `m8-data`); they are not rerun. The setting without rules is recounted, and it must equal 8c-1's R1-and-R2 counts at every point, as a consistency check.

### 6.2 After 9a-2: 9a-3 runs as pre-registered (28 November 2026)

**9a-2 record.** NOTES.md ("9a-2: equality rules made per use") and `eval/m9a2/RULES.md` have the details. The stage was checked independently: M9_PLAN.md's md5 is as given, RULES.md regenerates byte-identically, and the pooled sizes recompute from `eval/m9a2/sizes_N5/` and `sizes_N10/`.

- **Exactness and the off-switch.**
  - The recount without rules equals 8c-1's at all 400 points, at N = 5 and N = 10.
  - The off-switch gives 54 of 54 identical encodings.
  - The differentials with generated rules have 0 mismatches (3,000 comparisons, 430 proofs that use a rule), and dropping selection loses no proof.
  - The Lean suite with `rewrite` on loses no proof, and 4 expected failures become proofs.
- **Sizes**, pooled over 8a's 200 goals at N = 5:
  - The rules made per use give 0.867 of the clauses of 8a's rules (per goal, a median of 0.43; 151 goals are smaller), and 4.46 times the clauses without rules.
  - With `eqTrans` off, 0.759 of 8a's. N = 10 is similar.
  - Groundness falls from 39% to 23% of the clauses, and decomposition grows from 58% to 74%. Level symbols are 18.6% of decomposition, against 38.3% with 8a's rules and 11.7% without.
- **The rules.** 2,352 in all, a median of 11 per goal:
  - substitution 410, congruence 537, and the equality core 1,405 (refl 553, symm 515, trans 337);
  - by row: ground 1,499, root 344, H 509;
  - 41 dropped because their statement could not be compiled, and none by the static motive check.
- **8a's 11 proofs.** 14 of the 17 substitution and congruence rules they used are generated. The other 3, in 2 proofs, rewrite with an equation whose matching side is a variable, so only the liberal variant has them. 9 of the 11 are proved at 8a's N.

**Decisions.**

1. **The nine deviations of NOTES.md ("Deviations, and points for the owner") are accepted.** They go into SPEC.md at the end of the milestone. They are:
   - the static motive check never fails on a natural rule, and is kept as a safety net;
   - instance positions are sound, but excluded by eligibility;
   - a wrong context is caught by the decoder's new check that a rule's proof proves its clause;
   - eigenvariables count as source symbols;
   - kinds by place, where a substitution rule of `Eq` acts as transitivity;
   - the settings of the measurement, and the liberal count;
   - the decoder's syntactic match for rule heads (`synMatch`);
   - the expected failures that became proofs, with their expectations unchanged.
2. **9a-3 runs exactly as pre-registered in section 4,** with `eqTrans` on and strict selection.
3. **Trimming the rule set is decided after 9a-3,** from its record of the rules each proof uses, by kind and row. Candidates are the `H` row of the equality core, `symm` and `trans`.
4. **A typed middle variant** between strict and liberal selection is left open for after 9a-3. In it, a variable side of a source would match only nodes of its own type.
5. **`M9_DESIGN.md` is kept in the repository.** It sits at the root of `m9`, identical to the claude.ai project's copy, so that Claude Code can read the design the plan follows.
6. **Clarification of 4.4 for group 1.** An 8c-1 proof "used none of the probe's rules" when its record's `probe_extra_used` is empty, so that it used milestone 7's H alone. A proof that used `Eq.refl`, `Eq.symm` or `Eq.trans` as added by the probe counts as using the probe's rules. Such a goal is listed, not a stop, because the equality core of `rewrite` is made per use and may not include that constant at that type.

### 6.3 After 9a-3: trimming that keeps every proof (29 November 2026)

**9a-3 record.** NOTES.md ("9a-3: evaluation") and `eval/m9a3/EVAL9A.md` have the details. The stage was checked independently:

- M9_PLAN.md, M9_DESIGN.md and the sample have the md5 sums given, and `SolveBySat/` is unchanged;
- EVAL9A.md regenerates byte-identically;
- the outcomes recount from `eval/m9a3/runs/results.jsonl`;
- the comparison with 8c-1 and the exactness check recompute from the per-N records.

No stop rule fired, and there was no decoder failure.

| group | runs | proved | earlier |
| --- | --- | --- | --- |
| 1: 8a's rewriting goals, Tier B | 100 | 38 | 16 in 8c-1 |
| 1: 8a's rewriting goals, Tier A | 50 | 7 | 5 in 8c-1 |
| 1: 8a's controls | 50 | 49 | 50 in 8c-1 |
| 2: fresh rewriting goals, Tier B | 100 | 41 | none in milestone 7 |
| 2: fresh rewriting goals, Tier A | 50 | 8 | none in milestone 7 |
| 3: fresh controls | 50 | 50, each at milestone 7's N | 50 |

- **Group 2.** Applied to its populations, it gives about 347 Tier B goals (Wilson 95%: 270 to 430) and 76 Tier A goals (39 to 135). 46 of its 49 proofs are of goals that milestone 7 certified as "no proof ≤ 10".
- **Group 1.** 68 of 8c-1's 71 proofs are found again, 65 at the same N and 3 at a lower N (NOTES.md says 64 by a slip). The three not found again:
  - a control lost to the memory cap;
  - two goals whose equation has a variable on the matching side, outside strict selection.
- **The limits.** Of the 300 rewriting runs, 111 ended at the solver's time limit and 69 at the memory cap.
- **The rules.** 131 rule nodes are used in the 193 proofs:
  - congruence 93, substitution 24, and the equality core 14 (refl 3, symm 6, trans 5);
  - 19 more nodes are on `propext` paths.

  The equality core is 60% of the rules made.

**The owner's guiding aim** (29 November 2026): capture as many of the proofs mathematicians write as possible with the CNF, within reason. M9_DESIGN section 1 now states it. Reductions of the CNF keep every proof of the class, as in milestone 8. A narrower class is accepted only as a stated choice, and every choice of that kind is revisited.

**Decisions.**

1. **9a-3 is accepted.** M9_DESIGN 6.2 is updated to what was built:
   - the compiler builds and stores each equality rule's proof term;
   - `verbose` gives no reason per rule.
2. **9a-4: trimming that keeps every proof**, pre-registered below. No rule is dropped on the grounds that it is rarely used.
3. **Selection breadth.**
   - The typed middle variant is deferred to a later stage of milestone 9, after 9b and 9c, when the whole rule set is tuned. `B/Option.choice_eq_some/9` and `A/Int.le_of_add_le_add_left` are named targets that it must prove.
   - In 9a-4 the liberal variant becomes a documented user option, `rewriteLiberal`, off by default. Adding rules can only add proofs, so the option loses none.
4. **Defaults** are decided at the end of milestone 9. Claude suggests `iffEq` on and `rewrite` off.

**9a-4, pre-registered.**

- **What may be removed.** A generated rule may be left out only in two cases:
  - **Duplicate.** Its compiled clause equals another kept clause up to a renaming of variables and an order of premises, with the same locality or a wider one. The other clause may be a generated rule or a clause of H.
  - **Covered.** Its clause is an instance of another kept clause B. Under one substitution σ of B's variables, B's head and premises become the rule's head and premises, up to the order of premises. B must also be available wherever the rule is: B is global, or B is local to the root, or both are local to the same goal position. And every variable of B must occur in B's head or premises, so that matching and the children determine it.

  The example to check first is `Eq.trans` at a type τ where the substitution rule of `Eq` at position 1 at τ is made. That rule's clause is `a = b → b = c → a = c`, so it duplicates `Eq.trans` at τ.
- **Why this keeps every proof at the same N.** In any proof, a node that applies the removed rule can apply B instead:
  - its premises are the same up to order, so it keeps the same children, and N is unchanged;
  - B's variables take the values σ gives them, which are determined, well typed and in scope, because the rule's own values were;
  - the order of children may change, and symmetry breaking (SPEC 6.10) allows any proof to be renumbered.

  Claude Code writes this argument in NOTES.md, checked against the encoding, before building.
- **The flag.** `rewriteTrim`, on by default once 9a-4 accepts it, as milestone 8 decided for exact reductions. With it off, the CNF is byte-identical to 9a-3's.
- **Tests.**
  - **The off-switch:** with every milestone 9 option off, the 54 encodings; and with `rewriteTrim` off, 9a-3's CNFs for a fixed sample of 20 of its specs.
  - **The differentials** with generated rules. The reference prover runs on the untrimmed forest and the encoder on the trimmed one. Their answers must agree at every N up to 5: provability and minimal N, with 0 mismatches.
  - **A mutation check.** Leaving out one rule that is neither a duplicate nor covered must give differential mismatches.
  - **The Lean suite** with `rewrite` and `rewriteTrim` on: no proof lost, every N unchanged, and the model check passes.
  - **`rewriteLiberal`** gets one Lean test: a goal that needs a rule only the liberal variant makes.
- **Measurement first.** On 9a-3's 400 specs, take the `countOnly` counts at N = 5 with `rewriteTrim` off and on. Record the rules removed, by reason and kind, and the clauses per family.
- **Decision rule.** The 400 runs of 9a-3 are repeated with `rewriteTrim` on only if the pooled clauses at N = 5 over its 300 rewriting specs fall to at most 0.9 of 9a-3's. Otherwise `rewriteTrim` is accepted on the measurement and the tests alone, and milestone 9 goes on to 9b.
- **The rerun, if it is made.** It uses the same specs, settings and limits as 9a-3, with `rewriteTrim` on.
  - **Stop rule.** A goal that 9a-3 proved is not proved, or is proved at a different N, and the run did not end at a limit before 9a-3's N.
  - A proof found where 9a-3 ended at a limit is reported.
  - The report compares outcomes, N and sizes with 9a-3, goal by goal.

### 6.4 After 9a-4: 9b is planned (30 November 2026)

**9a-4 record.** NOTES.md ("9a-4: trimming that keeps every proof") and `eval/m9a4/TRIM.md` have the details. The stage was checked independently:

- M9_PLAN.md and M9_DESIGN.md have the md5 sums given;
- TRIM.md regenerates byte-identically;
- the pooled ratio recomputes from `eval/m9a4/sizes_N5/`;
- the rerun recomputes against 9a-3's results.

What it found:

- **The argument** is written in NOTES.md, with seven conditions for a cover and the cases left out.
- **Rules removed:** 1,388 of 4,589, 228 as duplicates and 1,160 as covered.
- **Clauses** over the 300 rewriting specs at N = 5 fell to 0.861 of 9a-3's, under the threshold of 0.9, so the rerun was made.
- **The rerun:**
  - no proof lost, and every proof at 9a-3's N;
  - one proof gained, `A/Nat.add_right_comm` at N = 6;
  - 70 runs reached a higher N, and 12 timeouts became memory crashes at the next N.
- **The tests:**
  - the off-switches gave 54 of 54 and 20 of 20 identical encodings;
  - the differentials, with the reference on the untrimmed forest, gave 0 mismatches over 1,430 comparisons;
  - the mutation check fired;
  - the Lean suite gave 191 equal calls.
- **The deviations are accepted:**
  - the testing option `outcomeLog`;
  - the `mutant` marker;
  - sorted logs;
  - 9a-2's checks pinned to trimming off;
  - two `verbose` guards pinned to R1 and R2 on.
- **`rewriteTrim` is on by default.** It changes nothing without `rewrite`. `rewriteLiberal` is a documented user option, off by default.

**Decisions on 9b** (the owner, 30 November 2026). They answer M9_DESIGN 10's questions on family 1.

1. **Resume, not copies.** A case child resumes its parent's goal position. This is accepted on the condition that it loses no proof and does not grow the CNF; 5.1 gives the reasons, and 5.2 and 5.4 check them.
2. **Generic over the goal.** An elimination clause is made once and conditioned on `gp(α, g)`, not made per goal position. `byContradiction`, when it comes, is the exception. The same condition applies.
3. **9b first covers the forced moves:** `Or.elim`, `Exists.elim` and `False.elim`. `byContradiction` and `byCases` follow as 9b-2, after 9b's results.
4. **A benchmark of mathematical proofs** is added to 9b's evaluation (5.3). It is written before the code.

Section 5 replaces "Later stages" with the plan of 9b (5.1 to 5.5) and the later stages (5.6).

### 6.5 Two fixes to 9b's argument, before any 9b code (30 November 2026)

Claude Code stopped at step 4 of the 9b prompt, as that step requires, because two parts of 5.1 do not hold as written. Steps 1 to 3 were done: the plan's edits (md5 `66674d24…`), and the benchmark `Test/MathBench.lean` with its manifest `eval/m9b/bench.jsonl`, committed before any 9b code.

**Fix 1: fresh copies of the elimination clause's frame.**

5.1 says the elimination clause's frame, copied into the case child's goal slots, is distinct from the resumed goal's frame, so the two do not clash. That fails in two cases:

- **The source clause is a local hypothesis.** Its frame Env(e) is then part of the frame of the goal position it belongs to, and so of any goal below it, including the resumed one.
- **The elimination clause is applied inside the proof of one of its own premises.**

In both cases, one slot of the case child gets two links that can require different values. This happens only when a goal position is entered twice on one branch. It can lose a proof, but never makes a false one.

**The fix.** The case position gets fresh copies of the elimination clause's frame, and the case hypotheses are compiled over those copies. Root eigenvariables keep their names: they have the same value everywhere, so their two links always agree, and `rewrite` still sees a case hypothesis such as `x = a` through `x`'s symbol and the root row. The copies only rename variables, so the fix loses no proof.

**Fix 2: built-in rules at a resuming node.**

5.1 says both that "`u` names a node that entered its goal position" and that "built-in rules of g stay usable at a resuming node". The two contradict each other, because a built-in rule needs `u(β, β)` at its own node (SPEC 6.3).

**The fix.** The entering restriction applies only to local clauses that are not built-in rules. A built-in rule names its own node, as before. This loses no proof and adds no clause.

**Deviations, accepted:**

- **A shared resume literal.** `r(α, β)`, "β is a case child of α", is shared by all elimination clauses. It is equivalent to 5.1's `cl(α, e) ∧ y(α, β, k) ∧ gp(α, g) ⇒ gp(β, g)`, and the resume links then cost about N²·G·F·W once, not once per elimination clause and case. This is smaller, and loses no proof.
- **Eigenvariable slots are always resume-linked,** even where frame pruning would drop them. They are grounding candidates, so they must never be left free.
- **No elimination clause for a head `∃ x : P, A` over a proposition `P`,** with a note. This follows SPEC 2.1, which rejects a target `∃` over a proposition.

The argument of step 4, with both fixes, is recorded in NOTES.md ("9b: family 1") and committed before step 5.

### 6.6 After 9b: a new test machine, the memory reruns, and selection measured first (30 November 2026)

**9b record.** NOTES.md ("9b: family 1") and `eval/m9b/EVAL9B.md` have the details. The stage was checked independently:

- M9_PLAN.md and M9_DESIGN.md on `m9` have the md5 sums given;
- the benchmark was committed (`87412f5`) before the argument and the code, and is unchanged;
- EVAL9B.md regenerates byte-identically;
- the outcomes recount per setting;
- group R recomputes against 9a-4: no proof lost, every proof at 9a-4's N, and 4 gained.

What it found:

- **The tests:**
  - the off-switches gave 54 of 54 and 20 of 20 identical encodings;
  - the differentials gave 0 mismatches over 3,000 comparisons, with 251 proofs using an elimination clause and 73 nesting two;
  - fix 1's forest loses its proof without the fresh copies;
  - the four mutation checks fire;
  - the Lean suite gave 212 equal calls.
- **The benchmark**, proved per setting: every option off 7, `cases` 24, `iffEq` and `rewrite` 9, all three 30. Of the 10 goals not proved with all three:
  - three exceed 10 nodes or time out;
  - three end at the memory cap;
  - three rewrite with an equation whose two sides are clause variables, so strict selection makes no rule for it (`list_mem_singleton`, `order_ge_or_lt_of_le`, `list_forall_mem_cons`);
  - one needs `List.mem_map`, which is rejected as not first order.
- **Group F:** 2 of 49 proved. **Group R:** 198 against 194, with no proof lost.
- **Sizes.** Pooled, `cases` adds 7% to group R's clauses and 60% to group F's.

**Decisions** (the owner, 30 November 2026):

1. **9b is accepted,** with its deviations:
   - the nested split's least N is 9;
   - `outcomeLog` can exceed the heartbeat limit with `cases`;
   - `report.py` was changed after the data, in what it prints only.

   From now on, every end record states `run_all`'s exit status.
2. **Selection breadth comes before 9b-2 and 9c.** It starts with a measurement, 9b-m below, of what the liberal variant gains and costs. The middle variant is designed from it. For a polymorphic lemma, the sides' types are clause variables too, so a variant restricted by type would select as the liberal one does.
3. **A new test machine.** From 9b-m on, the work runs on a second computer used only for computation:
   - CPU: an Intel Core i7-3930K, 6 cores and 12 threads, 3.2 to 3.8 GHz;
   - 15 GiB of memory and 2 GiB of swap;
   - Arch Linux.

   While runs are going, only Firefox, htop and Claude Code run alongside them. Results from the two machines are compared only through the calibration of 9b-m, because the solver's time limits depend on the machine.
4. **The memory reruns.** Every run of 9b that ended at the 2.5 GB cap is repeated on the new machine under a 10 GB cap, with every other setting and limit unchanged. This leaves about 5 GiB for the system and the other programs. Swap is disabled for the runs, so that a run either fits in memory or is stopped.
   - The 2.5 GB results stay as recorded, and the reruns are reported beside them.
   - Whether 10 GB becomes the cap for later stages is decided after 9b-m.

**9b-m, pre-registered.**

- **Calibration** on the new machine, at the old limits (2.5 GB cap, solver 20 s per call, N loop 120 s, watchdog 300 s, P = 1):
  - the full suite, with its exit status;
  - group B with all three options (40 runs);
  - the first 50 specs of group R in spec order.
  - **Stop rule.** Where 9b and the new machine both answered an N, the answers must agree, and every goal proved in both must be proved at the same N.
  - Also report the median ratio of solve times to 9b's, on N that both answered in over 1 s.
- **The memory reruns** (decision 4): every 9b run whose outcome was `crash` with cause `oom`, in groups B (all four settings), F and R, with its own spec and setting, under the 10 GB cap.
  - **Stop rules:** a decoder failure; or a proof at an N where 9b's answer was UNSAT.
  - **The report** gives the transitions from the crash: proved, certified "no proof ≤ 10", solver timeout, or still a crash. It also gives the peak memory.
- **The liberal variant** (decision 2), under the 10 GB cap:
  - group B with all three options and `rewriteLiberal` (40 runs);
  - group R with `cases` and `rewriteLiberal` added to 9a-4's settings (400 runs).
  - **Sizes.** The `countOnly` counts per family at N = 5, for groups R and F with `rewriteLiberal`. With `rewriteLiberal` off, the counts must equal 9b's sizes for 20 fixed specs, as a consistency check.
  - **Stop rule:** a goal that strict selection proved, in 9b or in its memory rerun, that the liberal run does not prove at or below that N, although it answered that N. Adding rules cannot remove a proof.
  - **Recorded:** the goals proved only with `rewriteLiberal`, with the rules their proofs use, and the rules made, by variant.
- **Pilot and projection.** Run 5 runs of each part first, then project the time. If the projection exceeds about 24 hours, propose a reduction and wait.
- **Report.** `eval/m9bm/MEASURE.md`, from the data files alone, with a data guard, regenerating byte-identically. It states facts.

### 6.7 After 9b-m: the cap, the machine, and the middle variant (2 December 2026)

**9b-m record.** NOTES.md ("9b-m") and `eval/m9bm/MEASURE.md` have the details. The stage was checked independently:

- `SolveBySat/` is unchanged since 9b;
- M9_PLAN.md and M9_DESIGN.md on `m9` have the md5 sums given;
- MEASURE.md regenerates byte-identically;
- `run_all` exited with status 0;
- the liberal stop rule and the size ratios recompute from the data files.

What it found:

- **Calibration.** The stop rule holds: the answers agree on all 415 N that both machines answered, and the 46 goals proved on both are proved at the same N. The new machine is slower for one run: solving takes 1.545 times as long as on the old one, and encoding 1.562 times.
- **The memory reruns** (117, at 10 GB):
  - 3 proved, 6 certified "no proof ≤ 10", 102 solver timeouts, and 6 still stopped by the cap;
  - the median peak is 5.7 GB;
  - with the reruns, B_all proves 31 (9b: 30) and R proves 200 (198).

  Most runs that crashed at 2.5 GB now end at the solver's time limit.
- **The liberal variant** (10 GB):
  - group B 30, against strict selection's 31; group R 188, against 200.
  - **5 goals are proved only with it:** `list_mem_singleton` (N = 4), `order_ge_or_lt_of_le` (8), `A/Int.le_of_add_le_add_left` (8), `A/Int.lt_add_of_sub_left_lt` (7) and `B/Option.choice_eq_some/9` (3).
  - **18 goals proved strictly are not proved with it,** each at a limit before strict selection's N. No stop rule fired.
  - **Sizes** at N = 5, liberal over strict: group R 6.62 pooled (median 3.47, 91 of 400 specs over 10 times), group F 1.81.
- **An internal error.** One liberal sizes spec (`main:A/List.getElem?_of_mem`, group F) raised the shape check of `installRule`. The liberal variant made a rule at a node under a binder of an H statement. The selection's clause kept the bound variable loose, where the compiled statement abstracts it as a clause variable.
  - No finished run had an internal error, and the shape check runs on every rule.
  - The owner decided (1 December 2026) to record it and continue, and to fix it first in the next stage. 9b-m forbade changes to `SolveBySat/`.
- **An owner decision during 9b-m** (recorded in NOTES): go on to the full run whatever the projection. The projection was 12.9 hours, so it was not needed.

**Decisions** (the owner, 2 December 2026):

1. **9b-m is accepted.**
2. **The cap is 10 GB** for every later evaluation on the new machine. As before, swap is off, one run per shard.
3. **The time limits stay as they are** (solver 20 s per call, N loop 120 s, watchdog 300 s). Results are compared only within one machine. A stage that compares with an earlier one reruns its baseline on the new machine, at the same limits and cap.
4. **`rewriteLiberal` stays a user option, off by default.** Its fix comes first in 9a-5.
5. **The middle variant is designed (M9_DESIGN 6.5) and built in 9a-5**, pre-registered below. Whether `rewrite` uses it by default is decided at the end of milestone 9, with the other defaults.

**9a-5, selection breadth, pre-registered.**

**Step 1: the fix to the liberal variant.**

- The liberal variant makes no rule at an occurrence whose context contains a bound variable with its binder outside the context. Such a rule could not be built (each raised the shape check), so no finished result had one.
- **Tests:**
  - a regression test in Lean, with an H lemma of the form `∃ i, ∃ h : i < l.length, …`, and `cases`, `rewrite` and `rewriteLiberal`. It must compile without an internal error;
  - a mutation check: with the fix reverted, the test raises the internal error.
- **The sweep.** Compile, without solving, every spec of 9a-3, 9b and 9b-m, in every setting it was run in, before and after the fix.
  - The rule sets must be identical wherever compilation succeeded before: names, keys, contexts, rows and compiled clauses.
  - Report every spec that failed to compile before; 9b-m found one.
  - Then measure the liberal sizes of each such spec again.

**Step 2: the middle variant** (M9_DESIGN 6.5).

- **Three versions** are built, behind a testing option: `typed`, `untyped` and `reach`.
- **The user option `rewriteMiddle`** (off by default) uses the version chosen below. With `rewriteLiberal` on as well, the liberal variant is used, since it contains the middle one.
- **Tests:**
  - hand-made forests for each condition of the definition: reachability through a non-term position and through a binder, an open side with a type that unifies and one that does not, a clause-variable leaf, and strict selection unchanged. Each condition gets a mutation check: removing or inverting it makes a hand test fail;
  - the off-switch: with `rewriteMiddle` off, the 54 and 20 encodings are identical;
  - the differentials, encoder against reference prover, with each version's rules on random forests: 0 mismatches;
  - Lean tests: at least two of the five goals below, proved with `rewriteMiddle` and checked by the kernel.
- **Reported, not a test:** on the same random forests, how often the reference prover with the liberal rules finds a proof at a lower N than with each version's.

**Step 3: selection, before any run.**

- **The invariant.** For every spec of groups B, F and R, in every setting, before trimming and by key: strict ⊆ `typed` ⊆ `untyped` ⊆ `reach` ⊆ liberal (fixed). A violation stops the stage.
- **Qualification.** Use the recorded proofs of the 5 goals proved only with the liberal variant: 7 proofs in all (`lib_B` 2, `lib_R` 3, `lib_named` 2).
  - A goal qualifies for a version if, for at least one of its recorded proofs, every rule the proof uses (by key, the equality core included) is in that version's rules before trimming, for that proof's spec and setting. 9a-4's trimming keeps every proof, so the proof is then available at the same N.
  - A goal that fails this check is run once with that version, in the setting of its proof, at 10 GB. It qualifies if it is proved at or below the liberal proof's N.
- **Sizes.** The `countOnly` counts per family at N = 5, for groups R and F, with each version. Report rules by kind and row, and the ratios to strict and to liberal.
- **The choice:**
  - `typed` if all 5 goals qualify for it;
  - otherwise `untyped`, if all 5 qualify for it;
  - otherwise `reach`, if all 5 qualify for it;
  - otherwise stop, and report which goals each version misses.

  The choice is recorded in NOTES.md and committed before any run.

**Step 4: the runs** (10 GB, the limits of decision 3):

- **Strict selection, the same-machine baseline:** group B with all three options (40 runs), and group R in its 9b settings (400 runs). These become the reference on the new machine for 9b-2 and 9c.
- **The chosen version:** the same 440 runs with `rewriteMiddle`.

**Stop rules:**

- a decoder failure;
- an internal error anywhere after step 1;
- a violation of the invariant;
- a sweep difference in step 1;
- at an N that both strict selection and the chosen version answered, strict SAT and middle UNSAT. A goal strict selection proved must be proved at or below that N whenever the middle run answered that N. Adding rules cannot remove a proof.

**Pilot and projection.** Run 5 runs of each part of step 4 first, then project the whole stage. If the projection exceeds 48 hours, propose a reduction and wait.

**Report.** `eval/m9a5/SELECT.md`, from the data files alone, with a data guard, regenerating byte-identically. It covers:

- the fix and the sweep;
- the invariant;
- the qualification of each version, goal by goal;
- the sizes per version;
- the outcomes of the chosen version against same-machine strict selection, goal by goal where they differ, with the 5 goals and the rules their proofs use;
- the random-forest measurement against the liberal variant.

It states facts.

### 6.8 After 9a-5: `typed` chosen, and 9c before 9b-2 (3 December 2026)

**9a-5 record.** NOTES.md ("9a-5: selection breadth") and `eval/m9a5/SELECT.md` have the details. The stage was checked independently:

- M9_PLAN.md and M9_DESIGN.md on `m9` have the md5 sums given;
- the code follows M9_DESIGN 6.5;
- SELECT.md regenerates byte-identically;
- the outcomes and stop rules recompute from the four results files;
- `run_all` exited with status 0.

What it found:

- **The fix to the liberal variant.** The sweep compared 1,948 compilations with 0 differences. The one spec that failed before now compiles.
- **The invariant** strict ⊆ `typed` ⊆ `untyped` ⊆ `reach` ⊆ liberal holds on all 980 records.
- **Qualification.** Every version has every rule the 5 liberal-only proofs used, so **`typed` was chosen**, as the narrowest.
- **Sizes at N = 5,** each version over strict selection, pooled (median):

  | group | `typed` | `untyped` | `reach` | liberal |
  | --- | --- | --- | --- | --- |
  | R | 3.89 (1.84) | 4.54 (2.64) | 5.05 (3.08) | 6.62 (3.47) |
  | F | 1.58 (1.56) | 1.66 (1.69) | 1.67 (1.69) | 1.85 (1.81) |

- **The runs,** on the new machine at 10 GB, strict selection against `typed`, with no stop:
  - group B: 29 against 30. `typed` gains `list_mem_singleton` and `order_ge_or_lt_of_le`, and loses `list_mem_of_mem_cons_of_ne` to a timeout at N = 6.
  - group R: 196 against 194. `typed` gains `A/Int.le_of_add_le_add_left`, `A/Int.lt_add_of_sub_left_lt` and `B/Option.choice_eq_some/9`, and loses 5 goals to timeouts at or before strict selection's N.
  - Every goal proved by both is proved at the same N.
  - In group R, the certified "no proof ≤ 10" answers fall from 27 to 15.

  The 5 goals of 9b-m are all proved with `typed`, at the liberal variant's N.
- **Random forests.** The differentials gave 0 mismatches for every version. On 600 forests, the liberal rules never gave a proof at a lower N than any version did.
- **A deviation.** The first end record failed: step 1's regression test exceeded the default heartbeat limit with `nodeBounds` off. Its limit is lifted for that call only, with its expected message unchanged.

**Decisions** (the owner, 3 December 2026):

1. **9a-5 is accepted,** with its deviation.
2. **`rewriteMiddle` stays a user option, off by default, with the version `typed`.** Whether `rewrite` uses it by default is decided with the other defaults at the end of milestone 9, after 9c's results.
3. **9c, family 2 (M9_DESIGN section 5), comes before 9b-2.** The reasons:
   - "By induction on n" and "either n = 0 or n = k + 1" are among the commonest moves of written proofs (M9_DESIGN section 3);
   - E5 counts 65 goals blocked by family 2 alone, against 4 by family 1;
   - none of 9b's benchmark failures needed `byContradiction` or `byCases`.

   9b-2 follows, if the evidence still calls for it.
4. **The runs of 9a-5's strict selection** (`strict_B`, `strict_R`) are the same-machine baseline for 9c.

**9c, planned and pre-registered.**

**What is built.**

- **The option** is `solve_by_sat.induction` (default false), also `(induction := true)` in the tactic call. For each candidate binder it gives two elimination rules:
  - a **case analysis**: one case child per constructor, with no induction hypothesis;
  - a **structural induction**: one induction hypothesis per recursive field.

  The case analysis is the induction with its hypotheses left out. It is kept separately because it is smaller, and because `cases n` is a common move in its own right.
- **Candidate binders.** A binder `b` of a goal position `g` is a candidate if all of these hold:
  - `b` is a data binder, an eigenvariable of `g` (M9_DESIGN 5.3);
  - its type is an inductive type in `Type u`: not in `Prop`, not indexed, not mutual, and not nested. Parameters are allowed, so `List α` is a candidate.
- **Which eliminator.**
  - **The default** is the one Lean's own tactics use: a registered `induction_eliminator` or `cases_eliminator` for the type if there is one, otherwise `T.rec` and `T.casesOn`. For `Nat`, the cases are `0` and `n + 1`, matching the core lemmas.
  - **A testing option** selects the raw `T.rec` and `T.casesOn` instead, for the test of M9_DESIGN 5.4.
  - Every name is checked against the toolchain, and each eliminator used is checked to have the shape the encoding assumes: a motive over the major premise only, and one minor premise per case.
- **The encoding: re-entry with substitution** (M9_DESIGN 5.2). A rule on `b` is applied at a node α. Each case child β re-enters `g`:
  - **binders before `b`:** β's goal slots are linked to α's;
  - **`b`:** β's slot is set to the case's term, a constructor applied to fresh eigenvariables introduced at β, or `k + 1` for `Nat`'s eliminator;
  - **binders after `b`:** they get fresh eigenvariables at β, and the Prop binders after `b` are introduced again as local clauses of `g` at β.
- **Induction hypotheses.** One per recursive field `k`. Each is a local clause owned by (rule, case, field):
  - its head is `tgt(g)` with `b`'s slot set to `k`;
  - the binders after `b` are its clause variables, which gives the generalisation;
  - the Prop binders after `b` are its premises.

  It is usable only below its case child, as 9b's case hypotheses are.
- **Where a rule applies.** At a node in `g` where `b`'s value is an eigenvariable of `g`: introduced by entering `g`, or by re-entering it at an earlier binder. It never applies where `b`'s slot holds a substituted term. Nested induction, first on `n` and then on a later `m`, is allowed.
- **Scope.** α's eigenvariables and local clauses stay in scope below β, as they do in the Lean term. The fresh eigenvariables of β are kept inside β's subtree by the existing scope and escape constraints (SPEC 6.7). The argument must settle which introducer `u` may name for a local clause of `g` that both α and β introduce.
- **Motives** are checked statically, at compile time, for every candidate binder and both rules (M9_DESIGN 5.3). A candidate whose motive fails is dropped and reported.
- **Node bounds** (SPEC 6.10.1) are extended soundly to re-entry edges, which make `g` reachable from itself. Weak bounds for these rules are acceptable. The argument is written in NOTES.md and checked on models.
- **The decoder** builds the eliminator application with the motive `fun b => ∀ (binders after b), target`. It replays each case body under the case's eigenvariables, its induction hypotheses and the re-introduced binders.

**The argument first.** Before any 9c code, Claude Code writes in NOTES.md:

- the proof-class rules (SPEC 2.2, extended);
- the encoding;
- why it is exact for that class.

If any part of this plan does not hold as written, it stops and reports, as 9b's step 4 did (6.5).

**Tests.**

- **The off-switch.** With `induction` off:
  - the 54 encodings;
  - with `iffEq`, `rewrite` and `cases` on, 9b's CNFs for 20 fixed specs;

  each byte-identical.
- **Lean tests** in `Test/M9cLean.lean`, each at its least N with its minimality check, and each failing with the no-proof message when `induction` is off:
  - `∀ n : Nat, n = 0 ∨ ∃ k, n = k + 1`, by case analysis;
  - `∀ n, P n` from hypotheses `P 0` and `∀ k, P k → P (k + 1)`. It must succeed with the default eliminator and fail with the raw `Nat.rec`;
  - a generalised induction hypothesis: the step uses the hypothesis at a different value of a later binder;
  - with `rewrite`: an induction whose step needs a congruence, such as `∀ n, 0 + n = n` with core lemmas chosen against the toolchain;
  - `List`: an induction on a list with listed lemmas;
  - a user-defined non-indexed inductive type, defined in the test file;
  - nested induction on two binders;
  - escape: a fresh eigenvariable of a case child cannot reach a goal outside its subtree. This needs a goal that would be provable only by such an escape, which must give no proof up to N = 6.
- **Differentials.**
  - Extend `Reference.lean` with the two rules, at the level of the proof class.
  - Add forest generators with data binders of small inductive types (a `Nat`-like type, and a `List`-like one with a parameter).
  - The encoder against the reference prover at every N up to 5: 0 mismatches.
  - Report how many proofs use each rule, and how many nest two.
- **Mutation checks.** Each must give mismatches or a decoder rejection, never a proof the kernel accepts:
  - `b`'s slot linked to α's instead of set to the case's term;
  - an induction hypothesis with `b` in place of `k`;
  - β's fresh eigenvariables replaced by α's;
  - a rule allowed where `b`'s slot holds a substituted term.
- **The Lean suite with `induction` on:**
  - no proof lost;
  - every proof at the same least N or lower;
  - the bounds model check passes.

**A benchmark of inductive proofs.** `Test/MathBench2.lean` and `eval/m9c/bench2.jsonl` are written and committed, with their md5 sums recorded, **before any 9c code**. `Test/MathBench.lean` is unchanged.

- **Size and areas.** 40 goals in core Lean and `Std`, without Mathlib, 8 in each of five areas:
  - case analysis on `Nat`, `Bool` and `Option`, with no recursion;
  - induction on `Nat`, with listed lemmas;
  - induction needing a generalised hypothesis;
  - lists: `++`, `length`, membership;
  - user-defined types: a small tree, a `Nat`-like type, and a structure to destructure.

  Lemmas taking a function argument, such as `List.map`, are avoided: they are rejected as not first order (SPEC 2.4).
- **Each goal has:**
  - an ordinary Lean proof by `intro`, `induction`, `cases`, `rcases`, `exact`, `apply`, `constructor` and `rw`, without `simp`, `omega` or `decide`, which must compile;
  - its H, the lemmas that proof uses;
  - a label: whether it needs `induction` alone, or also `cases`, `rewrite` or both;
  - **a hand count:** the number of nodes Claude Code expects its proof to need in the class, worked out before any 9c code. It is a prediction, used to diagnose failures, not a stop rule.
- No outcomes are pre-registered. N is at most 10.

**The evaluation** (10 GB cap; solver 20 s per call, N loop 120 s, watchdog 300 s; N from 1 to 10; node bounds, exclusive pairs and `rewriteTrim` on):

- **Group B2: the new benchmark,** in five settings:
  - every milestone 9 option off;
  - `induction`;
  - `iffEq`, `rewrite`, `cases`;
  - `iffEq`, `rewrite`, `cases`, `induction`;
  - the same with `rewriteMiddle`.
- **Group F2: corpus goals with family 2 obstacles.** The main-run goals that the compiler accepted, not proved in milestone 7, whose E5 obstacles all lie in families 3A, 1 and 2, with at least one in family 2.
  - Claude Code computes the population with E5's classification code (on `m7-data`), and records its size per tier.
  - The sample is up to 100 per tier, ranked by the SHA-256 of `"90501:<key>"`, ascending, ties broken by the key; all of them if fewer.
  - The settings are `iffEq`, `rewrite`, `cases` and `induction`.
- **Regression:**
  - group B, 9b's benchmark: `B_all` with `induction`, against 9a-5's `strict_B`;
  - group R: 9b's settings with `induction`, against 9a-5's `strict_R`.
- **Sizes.** The `countOnly` counts per family at N = 5, for groups R and F2, with and without `induction`.
- **Stop rules:**
  - a decoder failure, or an internal error;
  - **groups B and R:** at an N that both runs answered, 9a-5's answer SAT and 9c's UNSAT. A goal 9a-5 proved must be proved at or below its N whenever 9c's run answered that N;
  - **group F2:** a proof that uses no elimination clause, induction rule, generated rule or `propext` path, at an N where milestone 7's answer was UNSAT.
- **Pilot and projection.** Run 5 runs of each part first, then project the whole stage. If the projection exceeds 48 hours, propose a reduction and wait.
- **The report.** `eval/m9c/EVAL9C.md`, from the data files alone, with a data guard, regenerating byte-identically. It covers:
  - outcomes per group and setting, and proved at N;
  - the rules used, by kind;
  - the benchmark goal by goal, with its label and hand count;
  - the clauses added per family;
  - groups B and R against 9a-5.

  It states facts.

**Later: 9c-2, listed induction principles** (M9_DESIGN 5.1), such as strong induction. They need their own option, because the motive is a clause variable applied to arguments. They are planned from 9c's results.

### 6.9 Two fixes to 9c's plan, before any 9c code (3 December 2026)

Claude Code stopped at step 4 of the 9c prompt, as that step requires, because two parts of 6.8 do not hold as written. Steps 1 to 3 were done:

- the plan's edit (md5 `4fc222c7…`);
- the benchmark `Test/MathBench2.lean` and its manifest `eval/m9c/bench2.jsonl`, committed before any 9c code;
- the eliminators, checked against the toolchain. All have the assumed shape, and `Nat`'s are `Nat.recAux` and `Nat.casesAuxOn`, with the cases `0` and `n + 1`.

The argument of step 4 is in NOTES.md ("9c: family 2"). It settles the two questions 6.8 left to it:

- **The introducer `u`.** A local clause of `g` may name the node that entered `g`, or a re-entry child whose binder comes before the clause's binder. Both are hypotheses in scope in the Lean term.
- **Substituted slots.** A per-node literal marks a slot that holds a substituted term, and no rule applies there.

**Fix 1: candidate types.** 6.8 calls `Vector α n` indexed. On Lean 4.36.0 it is not. `Vector α n`, `Fin n` and `Subtype` are structures, and their constructors have a field that is a proof. Reflexive types, whose constructors take a function returning the type, and constructors with fields of function type, also pass 6.8's test. The encoding gives each field a fresh eigenvariable, which must be data, and an induction hypothesis of the form `motive k`. So none of these can be expressed.

**The fix.** A candidate type must also satisfy:

- **every constructor field is data:** not a proposition, and not of function type;
- **every recursive field has exactly the type `T` applied to its parameters.**

This keeps `Nat`, `List`, `Bool`, `Option`, `Prod`, `Int` and the benchmark's user types. It leaves out `Fin`, `Vector`, `Subtype` and reflexive types. The argument also states how a field whose type depends on an earlier field (as in `Sigma`) is handled: accepted, with the reason, or left out.

This narrows the class to what the encoding expresses, and loses no proof of the class. **Recorded for later:** `Fin`, `Subtype` and `Vector`, by turning a field that is a proof into a case hypothesis, as 9b does.

**Fix 2: one rule per candidate binder.** 6.8 makes two rules per candidate binder: a case analysis, and a structural induction.

- **For a type with no recursive field** (`Bool`, `Option`, `Prod`), the two differ only in the eliminator's name, so every proof would have a twin at the same N.
- **For a recursive type,** the case analysis is the induction with its hypotheses left out. A proof by case analysis is also a proof by induction, at the same N, with the induction hypotheses unused: the case children, their substituted slots and their re-introduced binders are the same. So the case analysis is covered by the induction, in the sense of 9a-4.

6.8's reason for keeping both ("it is smaller") is wrong: keeping both only adds clauses.

**The fix.** Each candidate binder gets one rule:

- **structural induction,** if its type has a recursive field;
- **case analysis,** if it has none.

The exception: if a type's case eliminator and induction eliminator give different case terms, both rules are kept, because then the induction does not cover the case analysis. The argument checks this for every type the candidate test accepts. For `Nat`, both give `0` and `n + 1`.

No proof is lost, and the CNF is smaller.

The argument, with both fixes, is committed before step 5.

### 6.10 After 9c: induction works on mathematical goals, and 9c-2 is planned (4 December 2026)

**9c record.** NOTES.md ("9c: family 2") and `eval/m9c/EVAL9C.md` have the details. The stage was checked independently:

- M9_PLAN.md and M9_DESIGN.md on `m9` have the md5 sums given;
- the benchmark was committed before the argument and the code, and is unchanged since;
- EVAL9C.md regenerates byte-identically;
- the outcomes and the comparisons with 9a-5 recompute from the results files;
- `run_all` exited with status 0.

What it found:

- **Group B2, the inductive benchmark** (40 goals), proved per setting:

  | setting | proved |
  | --- | --- |
  | every milestone 9 option off | 0 |
  | `induction` | 32 |
  | `iffEq`, `rewrite`, `cases` | 1 |
  | those with `induction` | 37 |
  | the same with `rewriteMiddle` | 36 |

  Every proof is at its hand count, except one: `cases_bool_not_not` at 9 against 7. The 3 goals not proved with every option are list goals that need induction and rewriting, and they time out.
- **Group F2, library goals** (139): 0 proved, 33 "no proof ≤ 10", 98 timeouts, 8 memory crashes. Their family 2 obstacles, from `eval/m9c/inputs/population_F2.jsonl`:

  | obstacle | goals |
  | --- | --- |
  | `casesOn` or `rec` of a type 9c accepts (`Array`, `Option`, `Bool`, `List`, `Nat`, `Prod`) | 47 |
  | a matcher (`…match_n`) | 35, and 3 more alongside an accepted type |
  | an `inductionOn` principle | 24 |
  | a type with a proof field (`Vector`, `Fin`) | 17 |
  | other eliminators | 13 |

  The 47 in scope end at 33 timeouts, 11 "no proof ≤ 10" and 3 crashes. Their other obstacles are the rewriting steps of `simp`, so they behave like 9a-3's rewriting goals.
- **Regression with `induction` added:** group B 27 against 9a-5's 29, and group R 191 against 196. 7 proofs were lost to timeouts, nothing was gained, and every goal proved by both runs is proved at the same N.
- **Sizes at N = 5,** with `induction` over without: group R 1.90 pooled (median 1.21), group F2 1.48 (1.24).
- **Deviations, accepted:**
  - `eval_run` looked up the benchmark's H names only by their full name. This was fixed for the run `bench2` after the first full run stopped, with no input changed;
  - `test_m9bdiff` did not build after `ElimKind.induct` was added. The fix requires the new count to be 0, which is stricter.

**Decisions** (the owner, 4 December 2026):

1. **9c is accepted,** with its deviations.
2. **`induction` stays off by default** until the defaults are decided at the end of milestone 9.
3. **9c-2 comes next** (below): listed induction principles, and types with proof fields.
4. **After 9c-2, milestone 9 closes,** with the defaults, the SPEC revision and the merge. 9b-2 (`byContradiction`, `byCases`) and 9d (route 3B) move to a later milestone, to be taken up only if the evidence calls for them.

**9c-2, planned and pre-registered.**

**What is built.**

- **Listed principles.** A new option, `inductionUsing := [p₁, …]` (default empty), meaningful only with `induction`. Each listed constant `p` is accepted if its type has the shape `∀ (params) (motive : T params → Prop), minor premises → ∀ (x : T params), motive x`, in any order of arguments, with these conditions:
  - `motive` is applied only to terms, never to itself or under another binder of `motive`;
  - each minor premise has the form `∀ ys, A₁ → … → Aₘ → motive s`, where each `Aⱼ` is either a proposition without `motive` or `∀ zs, Q₁ → … → Qₖ → motive t` with the `Qᵢ` free of `motive`;
  - the parameters, including instance arguments, are determined by unifying `T params` with the binder's type. Otherwise the principle is not used for that binder, and `verbose` says why.

  A principle that fails the shape test is rejected with a reason. `Nat.strongRecOn` (or its toolchain equivalent) and `Std.ExtDTreeMap.inductionOn` are expected to pass.
- **Its rule.** For a candidate binder `b` whose type unifies with `T params`, each accepted principle gives one rule, with one case child per minor premise. The case child re-enters `g` as in 9c:
  - `b`'s slot is set to `s`, over fresh eigenvariables for `ys`;
  - each `Aⱼ` without `motive` becomes a case hypothesis;
  - each `Aⱼ` with `motive` becomes an induction hypothesis: a local clause with head `tgt(g)` and `b`'s slot set to `t`, clause variables `zs` and the binders after `b`, and premises the `Qᵢ` and the Prop binders after `b`.
- **Types with proof fields.** A new option, `inductionProofFields` (default false), meaningful only with `induction`. With it on, 6.9's candidate test also accepts a type whose constructor fields are data or propositions, where a propositional field may mention earlier fields and parameters. A propositional field becomes a case hypothesis of its case child, compiled like 9b's. A field that does not compile as a clause is left out, as 9b leaves out such hypotheses. Fields of function type and reflexive types stay out. This brings in `Fin`, `Subtype` and `Vector`.
- **Unchanged:** 9c's rules, the eliminators, the motive checks and node bounds, which are extended to the new rules. With `inductionUsing` empty and `inductionProofFields` off, the CNF is 9c's.

**The argument first,** in NOTES.md ("9c-2"), before any 9c-2 code. It covers:

- the proof-class rules for listed principles and for proof fields;
- how the shape test decides acceptance;
- the encoding, and its exactness.

It also settles three questions:

- how a principle's parameters and instances are determined;
- how a case hypothesis's frame includes the fresh eigenvariables of earlier fields;
- whether a listed principle and 9c's default rule on the same binder can cover each other, as fix 2 of 6.9 did. A rule is left out only if another covers it.

If any part of this plan does not hold as written, Claude Code stops and reports, as 9b and 9c did.

**Tests.**

- **The off-switch.** With `inductionUsing` empty and `inductionProofFields` off:
  - the 54 encodings;
  - 9c's CNFs for 20 fixed specs with `induction` on;

  each byte-identical.
- **Lean tests** in `Test/M9c2Lean.lean`, each at its least N with its minimality check:
  - `∀ n, P n` from `∀ n, (∀ m, m < n → P m) → P n`, with the strong principle listed. It must fail without it;
  - a goal that needs the strong hypothesis at a value other than `n - 1`;
  - an `inductionOn`-shaped principle, on a structure defined in the test file;
  - `Fin`: a goal proved from a case's `isLt`. It must fail with `inductionProofFields` off;
  - `Subtype`: a goal proved from a case's `property`;
  - `Vector`: a goal that rewrites with a case's `size_toArray`;
  - rejection: a principle whose motive takes two arguments, such as `Nat.le_induction`'s, is rejected, and `verbose` says why.
- **Differentials.** Extend `Reference.lean` with the rules of listed principles and with case hypotheses from proof fields. Add forest generators for both. 0 mismatches at every N up to 5.
- **Mutation checks.** Each must give mismatches or a decoder rejection, never a proof the kernel accepts:
  - an induction hypothesis without its `Qᵢ` premises;
  - a case hypothesis from a proof field dropped (this must lose proofs);
  - a case hypothesis with the wrong field's eigenvariable;
  - a principle's parameters not unified with the binder's type.
- **The Lean suite** with both options on: no proof lost, and every proof at the same least N or lower.

**A benchmark extension.** `Test/MathBench3.lean` and `eval/m9c2/bench3.jsonl` are written and committed, with their md5 sums recorded, **before any 9c-2 code**. `Test/MathBench.lean` and `Test/MathBench2.lean` are unchanged.

- **Size and areas.** 24 goals, 8 in each of three areas:
  - strong induction on `Nat`;
  - other listed principles: principles defined in the file, such as two-step induction, or induction on a structure through its constructor;
  - `Fin`, `Subtype` and `Vector`, through their proof fields.
- **Each goal has:**
  - a Lean proof, as in 9c's benchmark;
  - its H and its listed principles;
  - a label;
  - a hand count of nodes, worked out before any 9c-2 code.
- No outcomes are pre-registered. N is at most 10.

**The evaluation** (the limits and cap of 6.8; node bounds, exclusive pairs and `rewriteTrim` on):

- **Group B3, the new benchmark,** in three settings:
  - every milestone 9 option off;
  - `induction`, `inductionUsing` (its listed principles) and `inductionProofFields`;
  - `iffEq`, `rewrite` and `cases` with those three.
- **Group F2 again,** 9c's 139 goals, with 9c's setting plus `inductionProofFields`. `inductionUsing` is each goal's family 2 obstacles that pass the shape test (oracle principles, as oracle H is). The F2 sample and specs are unchanged.
- **Regression:**
  - group B2: 9c's `B2_rwci` setting with `inductionProofFields`, against 9c's `B2_rwci`;
  - group R: 9c's R setting with `inductionProofFields`, against 9c's R.
- **Sizes.** The `countOnly` counts at N = 5 for groups R and F2, in 9c's setting and in 9c-2's.
- **Stop rules:**
  - a decoder failure, or an internal error;
  - **groups B2 and R:** at an N that both runs answered, 9c's answer SAT and 9c-2's UNSAT;
  - **group F2:** a proof that uses no elimination clause, induction rule, generated rule or `propext` path, at an N where milestone 7's answer was UNSAT.
- **Pilot and projection.** Run 5 runs of each part first, then project the whole stage. If the projection exceeds 48 hours, propose a reduction and wait.
- **The report.** `eval/m9c2/EVAL9C2.md`, from the data files alone, with a data guard, regenerating byte-identically. It covers:
  - outcomes per group and setting, and proved at N;
  - the rules used, by kind, with the listed principles by name;
  - the benchmark goal by goal, with its label and hand count;
  - the principles accepted and rejected, with the reasons;
  - the clauses added per family;
  - groups B2, R and F2 against 9c.

  It states facts.

### 6.11 A fix during 9c-2's evaluation, and the project's scope (5 December 2026)

**What happened.** 9c-2's steps 1 to 6 were done:

- the plan's edit;
- the benchmark extension, before any code (`1e3e103`);
- the principles and the argument (`32d0cb0`);
- the build (`590e71b`);
- the tests (`f541e3c`), with `run_all` at exit status 0.

The Lean suite's comparison runs at 800,000 heartbeats in both settings, by the owner's decision. `Test/M8Probe.lean`'s P2 exceeds the default 200,000 in both settings, and the default-heartbeat log is kept.

Step 7 then stopped, in group F2, on `main:A/Lean.Grind.Field.zpow_add_one`, with an internal error from the shape check of `installRule` (`rw.Ne.subst.2@root#5`). The data up to the stop is in git history at `b8e0506`.

**The cause** (Claude Code's diagnosis; it reproduces, and `inductionProofFields` alone causes it):

- With `inductionProofFields`, the instance binder `inst : Lean.Grind.Field α` passed the candidate test. Its constructor's proof fields became case hypotheses, among them `zero_ne_one : 0 ≠ 1`.
- The case hypotheses of proof fields, and those of listed principles' minor premises, are compiled from the constructor's or the principle's type **without the preprocessing of SPEC 4.1**. So `Ne` was not unfolded, and an `Ne` atom entered the forest.
- The rewrite selection made a rule for it. `installRule` preprocesses that rule's statement, which unfolds `Ne`, so the shape check saw the mismatch.
- The forest-level differentials cannot see this, because they do not go through Lean's preprocessing.
- **A second, smaller bug, in the harness.** `eval_driver.py` had no name for stop 17, so it exited 1 instead of 17. The stop itself fired.

**Decisions** (the owner, 5 December 2026):

1. **The fix.** The case hypotheses of proof fields and of listed principles' premises go through SPEC 4.1's preprocessing before they are split and compiled, like every other clause.
   - 9c's induction hypotheses and 9b's case hypotheses are built from statements already preprocessed, so they are unchanged. The argument in NOTES.md confirms this.
   - **Tests:**
     - a Lean test with a proof field and a listed premise that both use `≠`, each kernel-checked, with a rewrite rule built on them;
     - a mutation check: without the preprocessing, the test raises the internal error.
2. **Instance binders get no proof-field case analysis.** With `inductionProofFields`, a binder whose type is a class (an instance) is not made a candidate through its proof fields; it stays as 9c treats it. So 9c's behaviour and its recorded results are unchanged.
   - This is a stated choice. Taking an instance apart is not a move of written proofs, and its case hypotheses are stated over the constructor's fields, which the goal and the lemmas do not mention.
   - Claude Code counts how many of 9c's own candidate binders were instances (such as `[Inhabited α]`), so that the defaults at the end of milestone 9 can decide whether `induction` should leave out instances altogether.
3. **The harness fix.** Stop 17 gets its name, and the driver's self-test prints a stop of 17.
4. **The evaluation is redone from the pilot.** This run's data, up to `b8e0506`, is set aside and stays in git history. The pre-registered specs, settings and limits do not change.
5. **The checks before the pilot:**
   - a full build of every test target;
   - the 9c-2 tests: the off-switch, `M9c2Lean`, the differentials with their mutations, and the Lean suite;
   - the new test and its mutation check.

   The full `run_all` runs at the end, as usual. The fix acts only when the new options are on.

**The project's scope** (the owner, 4 December 2026):

- **The lazy option is not part of this project.** It becomes a separate project built on this one.
- **9b-2** (`byContradiction` and `byCases`) is done after 9c-2, before milestone 9 closes. This replaces 6.10's decision 4 for 9b-2.
- **9d (route 3B) is out of scope.** `claude/LATER.md` in the claude.ai project records it, with why it was set aside and when to come back to it, along with the lazy option and smaller optional items.
- **After 9b-2, milestone 9 closes:** the defaults, the SPEC revision and the merge.
- **Milestone 10 is the final milestone:**
  - a wrapper that searches over N;
  - a final evaluation with the defaults;
  - user documentation;
  - the owner's own testing of `solve_by_sat` before it ships, with fixes from that testing.

### 6.12 After 9c-2: 9b-2 is planned (6 December 2026)

**9c-2 record.** NOTES.md ("9c-2") and `eval/m9c2/EVAL9C2.md` have the details. The stage was checked independently:

- M9_PLAN.md and M9_DESIGN.md on `m9` have the md5 sums given;
- the third benchmark was committed before the argument and the code, and the earlier benchmarks are unchanged;
- EVAL9C2.md regenerates byte-identically;
- the comparisons with 9c recompute from the results files;
- the checks of 6.11 and the final `run_all` exited with status 0.

What it found:

- **Group B3** (24 goals): off 0; `induction` with `inductionUsing` and `inductionProofFields` 22; with `iffEq`, `rewrite` and `cases` too, 24.
  - Every proof is at its hand count, except `strong_cases`, which is at 7 against 8.
  - The principles used are `Nat.strongRecOn` (7 proofs), `Nat.caseStrongRecOn` and `Fin.induction`.
- **Group F2** (139): 0 proved.
  - Of its 54 family 2 obstacles, 28 pass the shape test. 21 of the 26 rejected have a motive of 2 to 6 arguments.
  - 104 listed rules were left out, as covered by 9c's default rule.
- **Regression.**
  - B2: 37 of 40, each at 9c's N.
  - R: 190 against 191, with one goal lost to a timeout at the same N.
- **Sizes at N = 5:** R 1.012 times 9c's, F2 1.017 times (median 1.000).
- **The instance count of 6.11.** 9c's candidate binders included 29 instances (R 20, F2 9), used in 0 proofs.
- **Heartbeats.** Listing `Nat.strongRecOn` adds rules on every `Nat` binder. It roughly doubles the heartbeats of two suite calls.

**Decisions** (the owner, 6 December 2026):

1. **9c-2 is accepted.** `inductionUsing` (empty) and `inductionProofFields` (off) keep their defaults until the end of milestone 9.
2. **9b-2 is built** as planned below, with three choices:
   - **Case splits on a proposition** are built on 9b: excluded middle, `p ∨ ¬p`, is given as a clause for each candidate `p`, and 9b's `Or.elim` makes the cases.
   - **Candidates** are the proposition atoms of the problem that contain no clause variable. Atoms with clause variables are a later extension, recorded in `claude/LATER.md`.
   - **Proof by contradiction is a rule of its own** (M9_DESIGN 4.1), taking one node. Built from excluded middle, it would take about three.
3. **Both options are off by default, and stay so.** The user decides whether `solve_by_sat` looks for a classical proof or only a constructive one. With both off, the tactic adds no classical axiom of its own; the lemmas in H keep their own axioms.

**9b-2, planned and pre-registered.**

**What is built.**

- **The options** are `solve_by_sat.byCases` and `solve_by_sat.byContra` (default false), also `(byCases := true)` and `(byContra := true)` in the tactic call. They are independent of each other and of `cases`.
- **Case splits (`byCases`).**
  - **The candidates** are the atom templates of the forest after preprocessing (SPEC 4.1), that is:
    - the targets of the goal positions;
    - the heads and premises of the clauses: H, local hypotheses, and the case hypotheses of 9b and 9c.

    A candidate contains no clause variable, and is not `True` or `False`. Generated rewrite rules are not a source of candidates. Candidates are deduplicated up to α-equivalence, after `Level.normalize`.
  - **For each candidate `p`,** there is a clause `p ∨ ¬p` with no premises and the proof `Classical.em p`. It is local where `p`'s variables are in scope:
    - global, if `p` is ground;
    - local to the root, if it uses the root's eigenvariables;
    - local to the goal position whose eigenvariables it uses.
  - **Its elimination clause** is made by 9b's `Or.elim` machinery, whether or not `cases` is on. With `cases` off, only these clauses get elimination clauses. The case hypotheses are `p`, and `¬p` (a clause with head `False` and premise `p`).
- **Proof by contradiction (`byContra`).** For each goal position `g` whose target is not `False`, there is an elimination rule with one case child.
  - **The case child** solves `False` with a local hypothesis `¬tgt(g)`: a clause with head `False` whose one premise **resumes `g` as it stood at the node α that applied the rule**. The premise child's goal slots are linked to α's.
  - **It applies** at any node in `g`: one that entered, resumed or re-entered it.
  - **The hypothesis** is local to (rule, case child), as 9b's case hypotheses are.
  - **The decoder** builds `Classical.byContradiction (fun h => p)`. Every name is checked against the toolchain.
- **Node bounds** (SPEC 6.10.1) are extended soundly to the new edges, including the resume edge from a premise child. Weak bounds are acceptable. The argument is written in NOTES.md and checked on models.
- **Unchanged.** With both options off, the CNF is 9c-2's.

**The argument first,** in NOTES.md ("9b-2"), before any 9b-2 code. It covers:

- the proof-class rules (SPEC 2.2 extended);
- the encoding;
- why it is exact for the class.

It must settle three questions:

- how a premise child of `¬tgt(g)` resumes `g` at the introducing node α, and how this fits 9b's resume literal `r` and its links;
- which introducer `u` may name for local clauses of `g` used inside the case child;
- the locality of the excluded-middle clauses over a goal position's eigenvariables.

If any part of this plan does not hold as written, Claude Code stops and reports, as in 9b, 9c and 9c-2.

**Tests.**

- **The off-switch.** With `byCases` and `byContra` off:
  - the 54 encodings;
  - 9c-2's CNFs for 20 fixed specs with every earlier milestone 9 option on;

  each byte-identical.
- **Lean tests** in `Test/M9b2Lean.lean`, each at its least N with its minimality check, and each failing with the no-proof message when its option is off:
  - by contradiction: `¬¬A → A`; `(¬B → ¬A) → A → B`; an order fact on `Nat` proved by contradiction from listed lemmas;
  - by cases: `(A → B) → (¬A → B) → B`; a split on `x ≤ y` for the goal's `x` and `y`, with listed `Nat` lemmas; a split on an equation `a = b`; one combined with `rewrite`;
  - **axioms:** for a test proved with both options off, `collectAxioms` reports no `Classical.choice`. For one proved with `byContra`, it does.
- **Differentials.** Extend `Reference.lean` with the excluded-middle clauses and the contradiction rule. Add generators with negations and `False`. 0 mismatches at every N up to 5.
- **Mutation checks.** Each must give mismatches or a decoder rejection, never a proof the kernel accepts:
  - the premise of `¬tgt(g)` linked to the case child's slots instead of α's;
  - `¬tgt(g)` usable outside its case child;
  - the decoder's excluded middle on `¬p` in place of `p`.
- **The Lean suite** with both options on: no proof lost, and every proof at the same least N or lower.

**A benchmark of classical proofs.** `Test/MathBench4.lean` and `eval/m9b2/bench4.jsonl` are written and committed, with their md5 sums recorded, **before any 9b-2 code**. The earlier benchmarks are unchanged.

- **Size and areas.** 24 goals, 8 in each of three areas:
  - proof by contradiction, in logic and orders;
  - case splits on a proposition, in logic, orders and equalities;
  - classical proofs combined with `cases`, `rewrite` or `induction`.
- **Each goal has:**
  - a Lean proof using `by_contra`, `by_cases`, `absurd` and the moves of the earlier benchmarks;
  - its H;
  - a label;
  - a hand count of nodes, worked out before any code;
  - **for a case split:** whether its proposition is a candidate under the rule above. Goals whose proposition is not a candidate are allowed, and are labelled so.
- No outcomes are pre-registered. N is at most 10.

**The evaluation** (the limits and cap of 6.8; node bounds, exclusive pairs and `rewriteTrim` on):

- **Group B4, the new benchmark,** in four settings:
  - every milestone 9 option off;
  - `byContra`, `byCases`;
  - `iffEq`, `rewrite`, `cases`, `byContra`, `byCases`;
  - the same with `induction`.
- **Group F3: corpus goals with classical obstacles.** The main-run goals that the compiler accepted, not proved in milestone 7, whose E5 obstacles all lie in families 3A, 1 and 2, with at least one classical constant. The classical constants are `Classical.byContradiction`, `Classical.byCases`, `Classical.em`, `Decidable.byContradiction`, `Decidable.byCases`, `Decidable.em`, `Classical.not_not` and `Decidable.not_not`.
  - Claude Code computes the population with E5's classification code and records its size per tier.
  - The sample is up to 100 per tier, ranked by the SHA-256 of `"90601:<key>"`, ascending, ties broken by the key; all of them if fewer.
  - The settings are `iffEq`, `rewrite`, `cases`, `byContra` and `byCases`.
- **Regression:**
  - group B, 9b's benchmark: `B_all` with `byContra` and `byCases`, against 9a-5's `strict_B`;
  - group R: 9b's settings with both options, against 9a-5's `strict_R`.
- **Sizes.** The `countOnly` counts at N = 5 for groups R and F3, with and without both options. Also record the number of `byCases` candidates per spec.
- **Stop rules:**
  - a decoder failure, or an internal error;
  - **groups B and R:** at an N that both runs answered, the baseline's answer SAT and 9b-2's UNSAT;
  - **group F3:** a proof that uses no elimination clause, contradiction rule, excluded-middle clause, induction rule, generated rule or `propext` path, at an N where milestone 7's answer was UNSAT.
- **Pilot and projection.** Run 5 runs of each part first, then project the whole stage. If the projection exceeds 48 hours, propose a reduction and wait.
- **The report.** `eval/m9b2/EVAL9B2.md`, from the data files alone, with a data guard, regenerating byte-identically. It covers:
  - outcomes per group and setting, and proved at N;
  - the rules used, by kind;
  - the benchmark goal by goal, with its label, hand count and candidate status;
  - the `byCases` candidates per spec;
  - the clauses added per family;
  - groups B and R against 9a-5.

  It states facts.

**After 9b-2,** milestone 9 closes (6.11).

### 6.13 Two fixes to 9b-2's plan, before any 9b-2 code, and the memory upgrade (6 December 2026)

**The memory upgrade.** On 6 December 2026, the test machine's memory was raised from 15 GiB to 31 GiB (`free -h`: 31Gi total, 2.0Gi swap). The owner's decision:

- the machine's ceiling is 24 GB, which leaves about 7 GiB for the system, Firefox and Claude Code;
- **9b-2 stays at the pre-registered 10 GB**, because its regression compares with 9a-5's runs at 10 GB (6.7, decision 3);
- the cap for milestone 10's final evaluation, which reruns its own baselines, is set by a later amendment;
- `MemorySwapMax=0` and one run at a time are unchanged.

CLAUDE.md and NOTES.md record this (`87ff8ee`).

**The stop.** Claude Code stopped at step 4 of the 9b-2 prompt, as that step requires, because two parts of 6.12 do not hold as written. Steps 1 to 3 were done:

- the plan's edit (`daf7870`);
- the benchmark `Test/MathBench4.lean` and `eval/m9b2/bench4.jsonl`, committed before any 9b-2 code (`3fda620`). 11 of its 12 case splits are on a candidate;
- the names and axioms. `Lean.collectAxioms` reports `Classical.choice` for a proof by contradiction, and nothing for a constructive one.

**A deviation, accepted.** Core Lean 4.36 has no `by_contra` tactic; it comes from Batteries and Mathlib. The benchmark's proofs use `apply Classical.byContradiction; intro hn`, which builds the same term. Milestone 10's user documentation says so.

**Fix A: excluded-middle clauses for candidates from case hypotheses.** 6.12 takes candidates from the case hypotheses of 9b and 9c. But it places each `p ∨ ¬p` clause in only three ways: global, local to the root, or local to a goal position. A case hypothesis such as `P x`, from `∃ x, P x`, uses the case position's own variables: the `∃` variable, the fresh copies of 9b's fix 1, or 9c's fields. None of the three placements fits.

**The fix.** Such a clause is local to that case position, introduced by the case child, as its case hypotheses are (9b's rule). The alternative, leaving these candidates out, would drop every split on a hypothesis that came from destructuring, which is a common move.

**Fix B: proof by contradiction as a built-in clause of `g`.** 6.12 describes the rule as an elimination rule with one case child. But a 9b case child resumes its parent's goal, and this one must prove `False`.

**The fix.** The rule is a built-in clause of `g`, as `Classical.byContradiction` is stated:

- its head is `tgt(g)`;
- its one premise is a new position with target `False` and the hypothesis `¬tgt(g)`. That hypothesis is a clause with head `False` whose premise resumes `g` at the node that applied the rule.

The proofs, the node counts, the Lean term and the locality are those of 6.12.

**The argument** (NOTES.md, "9b-2", `fb8bb88`) answers 6.12's three questions, with both fixes:

1. **The resume of `¬tgt(g)`'s premise.** Its premise child gets `g` through an ordinary premise, not through 9b's `r`. Its slots equal those of the node that applied the rule, through equality links, with `eig(g)` always linked. A new literal marks the child as resuming. **9c's substituted-slot literal is carried along this edge,** so that an induction never applies to a substituted slot. 6.12 did not say this, and the argument adds it.
2. **`u` inside the case child** names the node that entered or re-entered `g`, as in 9b and 9c. It never names the case child or a resuming node.
3. **Locality of an excluded-middle clause.** It sits in the innermost scope whose variables it uses. A re-entered goal position is handled through 9c's hypothesis positions.

The node-bound fixpoints already handle the new cycle, so their code does not change.

**Decision** (the owner, 6 December 2026): **fixes A and B are accepted,** with the argument's answers. The argument is committed before step 5.

### 6.14 After 9b-2: the defaults, and the close of milestone 9 (7 December 2026)

**9b-2 record.** NOTES.md ("9b-2") and `eval/m9b2/EVAL9B2.md` have the details. The stage was checked independently:

- M9_PLAN.md and M9_DESIGN.md on `m9` have the md5 sums given;
- the classical benchmark was committed before the argument and the code, and the earlier benchmarks are unchanged;
- EVAL9B2.md regenerates byte-identically;
- the comparisons with 9a-5 recompute from the results files;
- `run_all` exited with status 0.

What it found:

- **A bug, found by `run_all` before the evaluation and fixed** (`bd920ac`). A candidate from a case hypothesis can carry a universe level variable. Two tests cover it.
- **The heartbeat deviation.** The Lean suite's comparison runs at 3,200,000 heartbeats in both settings, by the owner's decision. `M9Lean`'s `m9b_nested` needs about 1.6 million with both options on, and is proved at the same N as without them.
- **Group F3 is empty,** 0 per tier (the owner's decision, 6 December 2026). Every one of the 207 population goals with a classical constant also has an obstacle out of reach, mostly `of_decide_eq_true`.
- **Group B4, the classical benchmark** (24 goals): every option off 0; `byContra` and `byCases` 15; with `iffEq`, `rewrite` and `cases` 19; with `induction` too, 21. By area:
  - proof by contradiction 8 of 8;
  - case splits 7 of 8;
  - combined 6 of 8.

  Every proof is at its hand count, except `split_em`, which is at 1 against 6.
- **The cost on goals that do not need the options.**
  - Group R's CNF at N = 5 is 3.47 times 9b's, pooled (median 2.47).
  - Group B: 21 proved against 9a-5's 29, with 8 lost to timeouts.
  - Group R: 187 against 196, with 10 lost to timeouts and 1 gained.
  - No stop fired, and every goal proved by both is proved at the same N.
  - **The profile of `m9b_nested`:** the forest grows from 6 goal positions to 49, and the CNF from 147,843 clauses to 4,375,285. Encoding takes 421 s of 543 s. The two options compound, because the excluded-middle hypotheses `¬p` create goal positions that get contradiction rules of their own.

**Decisions** (the owner, 7 December 2026):

1. **9b-2 is accepted,** with its deviations. `byCases` and `byContra` stay off by default. A cheaper placement of the contradiction rules is recorded in `claude/LATER.md`.
2. **The defaults of `solve_by_sat`:**

   | option | default |
   | --- | --- |
   | `nodeBounds`, `exclusivePairs` | on (milestone 8) |
   | `iffEq` | **on** |
   | `rewrite` (strict selection), with `eqTrans` and `rewriteTrim` | **on** |
   | `cases` | **on** |
   | `rewriteMiddle`, `rewriteLiberal` | off |
   | `induction` | off |
   | `inductionProofFields` | follows `induction`, unless it is set explicitly |
   | `inductionUsing` | empty |
   | `byCases`, `byContra` | off |

   - This default is 9a-5's measured strict setting: 29 of 40 on group B and 196 of 400 on group R, on the new machine.
   - **It is constructive.** The only axiom it adds is `propext`.
3. **Instance binders are never `induction` candidates.** 9c's candidates included 29 instances, used in no proof (6.11, 6.12).
4. **For milestone 10, the owner decided:**
   - **`solve_by_sat!`** tries the defaults first. If they fail, it turns on everything useful and constructive: `rewriteMiddle`, and `induction` with its proof fields.
   - **Classical moves are not part of `solve_by_sat!`.** They come from a shorthand, `(classical := true)`, which turns on `byCases` and `byContra` and works with either tactic.
   - **A "Try this" suggestion,** through core's `TryThis`. It offers the `exact` term and a pinned call: `solve_by_sat` with only the lemmas used, the N found and the options used. A test checks that every suggestion re-elaborates and closes its goal.

   Milestone 10 is planned after the merge, with the N-search wrapper, the final evaluation, user documentation and the owner's own testing (6.11).

**The close of milestone 9.**

1. **The defaults stage.**
   - **The defaults of decision 2,** and the instance rule of decision 3, are built in `CompileOptions` and documented in the tactic's docstring.
   - **Every existing test is pinned** to the options it was written for: where a test relied on the old defaults (every milestone 9 option off), it sets them explicitly. No test changes its meaning, and the off-switches still give milestone 8's 54 encodings and the 20-spec sets, byte-identical, with the options set off explicitly.
   - **The evaluation harness** sets every option explicitly, so that no recorded run depends on a tactic default.
   - **New tests:**
     - goals proved by a plain `solve_by_sat [H] (nodes := N)` through each default option;
     - `inductionProofFields` following `induction`, and set explicitly against it;
     - an instance binder getting no `induction` rule, with `verbose` saying why.
   - **A measurement:** the Lean suite with every milestone 9 option off, against the new defaults, at Lean's default 200,000 heartbeats. Record proofs at the same least N, lower and higher, gained, and lost to heartbeats or time. It is reported, not a stop. It tells milestone 10's documentation what the defaults cost.
   - **The full `run_all`,** with its exit status.
2. **The SPEC revision,** written by Claude in the claude.ai project. It covers milestone 9 as built, from these sources:
   - M9_DESIGN;
   - this plan's amendments;
   - the arguments in NOTES.md;
   - the reports of 9a-1 to 9b-2.
3. **The archive and the merge,** as for milestone 8 (M8_PLAN 4.7):
   - this plan's last amendment and the revised SPEC are committed on `m9`;
   - its head is tagged `m9-data`;
   - the code, the reports, their `report.py` files and the test fixtures are merged into `main` by a true merge;
   - every other file under `eval/m9a1/` to `eval/m9b2/` stays only on `m9-data`.

### 6.15 The defaults stage, and the end of milestone 9 (8 December 2026)

**The defaults stage.** NOTES.md ("End of milestone 9: the defaults") has the details. The stage was checked independently: M9_PLAN.md and M9_DESIGN.md on `m9` have the md5 sums given, the defaults in `CompileOptions` are those of 6.14, and `run_all` exited with status 0.

- **Pinning first.** Every test, executable and harness path that relied on a tactic default now sets its milestone 9 options explicitly, through a command `pin_option` that a suite's `-D` can still override, and through `Pin.m9Off`. With the defaults still unchanged, the whole of `run_all` gave the same results as 9b-2's end record (`4920f35`, exit status 0).
- **The defaults** (6.14, decisions 2 and 3) are built:
  - `iffEq`, `rewrite` and `cases` are on;
  - `inductionProofFields` is an `Option Bool` that follows `induction` unless set;
  - an instance binder (`isClass?`) is never an `induction` candidate, with a `verbose` reason. This replaces 6.11's narrower rule;
  - the docstring lists every option with its default, and says which options make proofs classical.
- **Tests.** `Test/M9Defaults.lean` covers:
  - the defaults;
  - a plain `solve_by_sat` through each default option at its least N (`iffEq` at 1, `rewrite` at 4, `cases` at 5);
  - `inductionProofFields` following `induction`;
  - an `[Inhabited α]` binder getting no rule;
  - `collectAxioms`: the defaults' proofs use `propext` at most.

  The off-switches are byte-identical with the options set off explicitly. One expected message in `Test/M9c2Fix.lean` changed by decision: the reason text of the instance rule. The binder still gets no rule, and the CNF and proof are the same.
- **The measurement.** The Lean suite, 306 calls at Lean's default heartbeat limit, with every milestone 9 option off against the defaults:
  - 107 proved at the same least N, 2 lower, 0 higher, 4 gained and **0 lost**;
  - the defaults raise the cost of some calls that do not need them, by up to 12.6 times in heartbeats, and the suite took 2,762 s against 1,087 s.
- **The end record:** `run_all` exit status 0, 625 min, tree `a382c40`.

**SPEC.md is revised for milestone 9** in the claude.ai project (md5 `daa6db0f2677a7af0a36163b661679bd`). It covers:

- the options and their defaults;
- the proof class with milestone 9's rules;
- the clauses each option adds (4.7), and the new literals (5.4);
- families 12 to 15 (6.12 to 6.14), and the extensions of the bounds and the exactness argument;
- the options' costs (7.6), and the decoder's recipes;
- the tests and validation, and every evaluation of the milestone (9.7).

Work set aside is in `LATER.md` in the claude.ai project.

**Milestone 9's result.**

- **Built, as options:**
  - `↔` as equations;
  - equality rules made per use, with three selections and exact trimming;
  - elimination of `∨`, `∃` and `False`;
  - induction and case analysis on simple inductive types, with listed principles and proof fields;
  - proof by contradiction and case splits on a proposition.

  Each was argued before it was built, tested against an extended reference prover, and evaluated with no stop.
- **On by default:** `iffEq`, `rewrite` (strict selection) and `cases`. These are constructive.
- **Off by default:** `induction`, because of its cost on goals that do not need it, and `byCases` and `byContra`, which are classical.
- **The benchmarks of mathematical proofs:** 31 of 40, 37 of 40, 24 of 24 and 21 of 24 with every useful option.
- **Rewriting** raised the estimated Tier B coverage from 27.9% to about 40%.

**The end of milestone 9.**

- **Archive.** The head of `m9`, with this amendment and the revised SPEC, is tagged `m9-data`. `m9` is then kept as an archive and takes no more commits.
- **Merge.** The code and the reports of `m9` are merged into `main` by a true merge, so every commit that NOTES.md and the reports cite stays reachable. The kept files are:
  - outside `eval/`, everything: the code, the tests and the four benchmarks, M9_PLAN.md, M9_DESIGN.md, NOTES.md, SPEC.md and CLAUDE.md;
  - in each of `eval/m9a1/` to `eval/m9b2/`, `eval/m9bm/` and `eval/m9end/`, the report and the `report.py` that writes it. For `eval/m9end/`, the report is `lean_suite/SUMMARY.txt` and the two `run_all` logs;
  - the fixtures that `Test/run_all.sh` reads.

  Every other file under those directories stays only on `m9-data`. Each report regenerates there, not on `main`.
- **Milestone 10, the last,** starts from the updated `main`, after its plan is written and accepted in the claude.ai project (6.11, 6.14).
