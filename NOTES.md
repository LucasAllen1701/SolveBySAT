# Implementation notes

Deviations from SPEC.md, places where the spec was wrong or unverified, and the reason
for each. Grouped by milestone.

## Environment

- Toolchain: Lean 4.36.0 (`lean-toolchain`), Lake 5.0.0. Lean core and `Std` only.
- Reference prototype verified on this machine: `tests.py` all 13 pass; `diff.py 1500 5`
  gives 7,500 comparisons, 2,461 provable, 0 mismatches, 157 forests with minimum ≥ 2
  (matches SPEC §9.3 exactly).

## Milestone 0: SAT plumbing

- **Bundled CaDiCaL (SPEC §3, "not verified").** Confirmed: Lean 4.36.0 ships
  `cadical` (v2.1.2) in the toolchain's `bin/`. `bv_decide` finds it as
  `IO.appPath.parent / "cadical"` with fallback `"cadical"` on `PATH`
  (`Lean/Meta/Tactic/BVDecide/TacticContext.lean`). `IO.appPath` is the `lean` binary
  only when running inside the elaborator; in a compiled test executable it is the test
  binary. So `Solver.findSolver` tries, in order: `$SOLVE_BY_SAT_SOLVER`,
  `IO.appPath.parent/cadical`, `Lean.findSysroot/bin/cadical`, `cadical` on `PATH`.
- **Addition: `SOLVE_BY_SAT_SOLVER` override.** Lets the tests run against another
  DIMACS solver (e.g. the prototype's `cdcl`, or `/usr/bin/cadical` 3.0.1). `-q` is
  passed only when the solver's file name is `cadical`. M0 passes with all three solvers.
- **Addition: model verification.** `runSolver` checks every returned model against the
  CNF and fails loudly otherwise; a buggy solver cannot produce a false SAT.
- **Addition to the acceptance tests.** Besides pigeonhole 7→6 and 300 random CNFs, M0
  checks (a) that constant folding in `addClause` preserves the meaning of each random
  clause set, and (b) the `eq`/`lt`/`amo` gadgets exhaustively against their meaning on
  300 random instances. A mutation of `lt` or `eq` (dropping one clause) makes (b) fail.
- **At-most-one** is pairwise, as in the prototype; the ladder encoding is milestone 6.
- **Lean API corrections** (not named in the spec, but affect the port): `String.trim`
  does not exist in 4.36.0; it is `String.trimAscii`, returning a `String.Slice`.
  `String.drop` also returns a `String.Slice`.

## Milestone 1: forest encoder

- **Port fidelity check (addition).** `Encode.encode` follows `enc.py` family by family:
  same emission order, lazy label allocation, constant folding. Test/M1 requires the
  variable *and* clause count of every forest test T1–T9 at every N = 1..6 to equal the
  prototype's (78 instances; table produced by `Test/proto/proto_counts.py`). The T1 per-family
  counts at N = 5 also equal the prototype's. This check found a real porting bug (rigid
  labels were not cached, so every use got fresh bits); the T-tests caught the same bug.
- **Prototype quirk: template height.** `enc.py`'s `height` recurses into Python strings,
  so a variable leaf counts 1 if its name is one character and 2 otherwise (T6's `cc`,
  and every variable in `diff.py`'s forests). This only widens `rank` (`RB`); it is not a
  semantic rule. `Term.height` counts every variable leaf as 1 (the prototype's value for
  one-character names, conservative w.r.t. a 0-height leaf). `proto_counts.py` patches
  `height` to this definition; on T1–T9 the generated sizes coincide with the unpatched
  prototype's anyway.
- **Rank width (SPEC §5.3).** The spec says `d` is "the greatest template depth"; the
  prototype (followed here) takes it as the height of the whole atom including the
  predicate level, with the variable-leaf convention above.
- **Symbol table.** The prototype keys the eigenvariable symbol as `('EV', 0)`, which would
  collide with a user constant named `EV`. Here the eigenvariable key is `none` and real
  symbols are `some (name, arity)`. No effect on the tests.
- **Skeleton reading** (SPEC §8 step 1) is pure, so `readSkeleton`/`renderSkeleton` live
  in `Encode.lean`, not `Decode.lean`; milestone 2's decoder will call them.
- **Differential generator.** `rnd_problem` is ported with the same shape probabilities,
  but Lean's forests differ from Python's because the RNG differs. Result on 1,500 seeds ×
  N ≤ 5: 7,500 comparisons, 2,551 provable, 0 mismatches, 167 forests with smallest
  proof ≥ 2 (prototype: 7,500 / 2,461 / 0 / 157).
- **Mutation checks** stop each worker at its first mismatch. The prototype ships no
  mutation script, so these are new code; both fire (scope off: e.g. seed 774 N 2; occurs
  off: e.g. seed 1444 N 2).
- **Parallelism.** The differential test runs in 4 worker threads (`test_m1 [seeds]
  [workers]`). With 8 workers, spawning the solver failed with ENOMEM on this machine
  (about 2.5 GB available); 4 is the default.
- **`Reference`** names eigenvariable constants `ev#k`, as `diff.py` does; a user symbol
  with that prefix would be misread. Only the generated forests use the reference.
- **Not yet built (by design):** the built-in `u(β, β)` clause of 6.3 (milestone 3), typing
  in 6.8 and the `open` bit (milestone 4). The prototype omits them too.

## Milestone 2: Lean front and back end for `∀`, `→`, atoms

- **Rank width replaced (instruction, milestone 2).** `RB = clog2(N·(rt + rh) + gh + 2)`,
  where `rt`/`rh` are the most rigid (non-ground application) positions in any target / any
  head, and `gh` the largest ground-term height. Reason it suffices: ground objects have
  rank = height ≤ gh; every active rigid object is a rigid position of its node's one target
  or one head, so a strictly increasing chain of non-ground classes above the ground terms
  has at most N·(rt + rh) members; eigenvariables have rank 0. All milestone 1 tests pass
  with it (T1–T9, differential 7,500 / 0 mismatches, both mutations fire). The CNFs are
  smaller (T1 at N = 5: 1,225 / 16,910 instead of 1,505 / 22,270). The size cross-check
  against the prototype runs with `EncodeOptions.protoRank := true`, which restores the
  old width, so that check still compares exact prototype numbers.
- **Static typing in 6.8 (instruction, milestone 2).** Compile records a type template for
  every static variable, every non-ground template position and every ground term. A
  grounding candidate is dropped when both its type and the variable's type are ground
  templates and differ; otherwise it is kept with no typing clause (the full rule is
  milestone 4). Type templates may contain `pi`/`lam` with de Bruijn `bvar i` leaves, so
  closed function types compare up to binder names; a type that cannot be compiled is
  "unknown" and filters nothing. Level objects and `⟨proof⟩` are never candidates for a
  clause variable (different kind; a clause variable is never a proof since Prop binders
  are premises). Test G2 shows the filter matters: without it the solver grounds
  `y : Nat` to `Q : Nat → Prop` and the decoder rejects the term.
- **Ill-typed grounding that only the full typing rule prevents (recorded per
  instruction, not an encoder bug).** With `h : ∀ (S : Type) (y : S), P0` and the context
  `T : Type, t : T, Q : T → Prop`, the goal `P0` has the 1-node proof `h T t`. The type of
  `y` is `S`, a clause variable, so the static filter cannot apply, and the model grounded
  `S := T`, `y := T`. The decoder reports: "ill-typed grounding of y#5 at node 0: the model
  gives T : Type, the variable has type T". Milestone 4's typing clause
  (`L(type of y) = L(type of candidate)`) forbids exactly this. Not in the test suite yet;
  it becomes a milestone 4 test.
- **Decoder: undetermined but grounded arguments (spec gap, SPEC §8).** §2.2 admits a
  clause variable whose value no equation forces, provided it equals a term occurring in
  the proof (groundness, 6.8). §8 recomputes values only with Lean's unifier and fails "if
  any metavariable remains", so it would report a bug on such valid models (G1:
  `h : ∀ y, Q y → P0`, `q : ∀ z, Q z`, `k : Nat`; the unifier only equates `y` and `z`).
  The decoder therefore reads the remaining values from the model: for each open slot it
  takes the candidate whose `sv` is true, rebuilds the candidate's expression (a ground
  term, an eigenvariable introduced at some node, or a template position of some node's
  instantiated target or head, reached with the same `decompose` used by Compile), and
  assigns it after checking the type in the variable's own local context (so scope is
  checked by Lean). This is the "second decoder" of §8, used to finish the term rather
  than only for debugging. Limitation: a ground term that contains a proof subterm has no
  closed expression; grounding to it fails with an explicit error.
- **Preprocessing of head types in the decoder.** Constant types in `H` are compiled after
  preprocessing (§4.1), but the decoder's head term has the original type. The decoder
  preprocesses the head's type before opening its binders, so the conclusion is
  syntactically the compiled head; otherwise reducible `isDefEq` would have to unfold
  `Not`/`GE.ge` itself.
- **Lean API and constant checks (spec written without a toolchain).**
  `Lean.Meta.instantiateMVars` does not exist; it is `Lean.instantiateMVars`.
  `MVarId.revertAll`, `MVarId.introN`, `forallMetaTelescopeReducing` (with a binder
  limit), `mkConstWithFreshMVarLevels`, `zetaReduce`, `Core.betaReduce`, `Core.transform`,
  `Meta.check`, `realizeGlobalConstNoOverloadWithInfo`, `Expr.eqv` exist as expected.
  `Nat.le_trans : ∀ {n m k : Nat}, n ≤ m → m ≤ k → n ≤ k` and
  `Nat.le_refl : ∀ (n : Nat), n ≤ n` match the spec, and `≤` elaborates on both sides
  to `@LE.le Nat instLENat`. `Not` is now tagged `@[implicit_reducible]` (`Ne`, `GE.ge`,
  `GT.gt` are `@[reducible]`); preprocessing unfolds the four by instantiating their
  definitions, so this does not matter.
- **Symbols (§4.4).** A constant `c.{l₁…lₘ} a₁…aₖ` is the symbol `c:<name>` over the levels
  then the arguments; its key is (name, m + k), which is equivalent to `(c, m, k)` since
  `m` is fixed per constant. Literals are `lit:<value>`, projections `proj:<S>:<i>`.
- **Milestone boundaries.** Until milestone 3, `∧ ∨ ∃ ↔ True` in targets and heads are
  ordinary atoms with a constant head. Universe-polymorphic constants in `H` and binders
  inside terms are rejected naming milestone 4; non-Prop constants in `H` name milestone 5.
- **Clause head before premises.** Compile reads a clause's head before its premises so
  that `Or.elim` is rejected for its bare-variable head (§2.1), not for a premise.
  Numbering is unchanged.
- **Unspecified details.** `(nodes := N)` defaults to 8 when omitted. `nodes := 0` fails
  with the "no proof" message without building a CNF. Option `solve_by_sat.verbose`
  reports the CNF size and the skeleton; `solve_by_sat.staticTyping` exists for test G2.
- **Tests.** L1–L4 and F4 as in §9.2. Minimality is checked with `#guard_msgs` on the
  exact "no proof with at most N−1 nodes" error, which is stronger than
  `fail_if_success` (that would accept any error). Extra tests: G1, G2, and rejection
  messages R1–R4.

## Milestone 3: connectives

Amendments to the spec given with milestone 3 (recorded here as instructed):

1. **Opaque atoms.** Every target and every clause head, connective or not, is also an
   opaque atom. A target `A ∨ B`, `∃ x, A`, `A ∧ B`, `A ↔ B` or `True` can be closed by its
   built-in rule or by a clause whose head is syntactically that proposition. A hypothesis
   whose head is `∨`, `∃` or `True` is kept as a clause with that opaque head; `∧` and `↔`
   heads get both the split clauses and the opaque one. (Tests A1a–A1c.)
2. **Root hypotheses that are not clauses.** A Prop binder of the root goal that cannot be
   compiled as a clause is introduced but gives no clause; the reason is reported under
   `solve_by_sat.verbose`. Constants listed in `H` are still rejected. This is applied per
   split path: e.g. for `h : A ∧ (∀ f : Nat → Nat, f 0 = 0)` the clauses `h` (opaque) and
   `h.left` are kept and `h.right` is dropped with a note. (Test A2; M2's R2 now expects
   the note and "no proof", and R2b keeps the rejection for a listed constant.)
3. **Scope test without universe polymorphism.** `(R : Nat → Nat → Prop) (r : ∀ n, R n n)`:
   `∃ x, ∀ y, R x y` fails with "no proof" at 6 nodes; `∀ y, ∃ x, R x y` succeeds (2
   nodes, minimal). (Test A3.)
4. **Decoder grounding.** A test where a grounded variable's value contains another
   grounded variable (A4a), and ground terms containing a proof (A4b). See the decoder
   entry below for how the representative is obtained.

Implementation notes and deviations:

- **Binders inside terms and the `open` bit, brought forward from milestone 4.** `∃ x, A`
  is `@Exists α (fun x => A)`, so the opaque atom of amendment 1 always contains a `fun`.
  Templates now have `lam`/`pi` over the binder type and the body, with de Bruijn
  `bvar:i` leaves (§4.4). Compile opens each term binder as a local declaration so types
  can still be inferred, and converts its variable back to `bvar:i`. The label gains the
  1-bit `open` field (§5.3): constant `open(t)` for rigid and ground objects, 0 for slots
  and eigenvariables. A slot can therefore never equal an open term, so no clause
  variable captures a bound variable. Open objects are never grounding candidates. The
  field is present only when some template is open (otherwise it would be the constant 0
  everywhere), so M1 forests keep their exact sizes. Open ground subterms (e.g. `bvar:0`)
  stay shared ground objects with `open = 1`. Sharing is sound because de Bruijn terms
  are equal exactly when they are α-equivalent. Type templates for positions under a
  term binder that mention the bound variable are "unknown".
- **Built-in clauses** (§4.2 table) are local to their goal position, with head = the
  target's opaque atom, and carry `cl(β, c) ⇒ u(β, β)` (§6.3). The prototype has no
  built-ins. `∃` over a proposition (`∃ h : P, Q`) is rejected (a witness would be a proof).
  An `∃` whose body is not a literal `fun` is η-expanded (`A := p w`).
- **Head splitting.** Each split path (opaque, `left`/`right` for `∧`, `mp`/`mpr` for `↔`,
  recursively) is compiled as its own clause, with fresh binders so split clauses share
  no static names, and with its own copies of the premise goal positions. The decoder
  rebuilds the clause proof from a recipe of steps: open binders as metavariables,
  `And.left`/`And.right`, `Iff.mp`/`Iff.mpr` with the extra premise as a metavariable.
  A component that is itself a `∀` adds binders (they are opened by the next step).
- **Ground representatives (amendment 4).** Each ground term records a representative
  expression when it has a closed one. A ground term whose proof subterm mentions a
  hypothesis (e.g. `⟨3, hp⟩` with `hp` a local hypothesis) has no representative that is
  valid in the decoder: the compile-time free variable `hp` is not the decoder's. So the
  decoder takes its representative from the replay instead: every occurrence of the term
  in a replayed target or head (at the same template paths) is a candidate expression,
  and the first one that is in the variable's scope and well typed is assigned (each
  attempt is rolled back on failure). Proof irrelevance makes any occurrence correct.
  Test A4b grounds `s` this way; its printed proof term shows `⟨3, hp⟩`.
- **Bug found by the decoder (soundness backstop).** The new `open` field reintroduced the
  M1 bug pattern: `return` inside `let l ← match …` in `Encode.lab` skipped the label
  cache for slots, so every use of a slot got fresh bits and matching constrained
  nothing. The decoder rejected every "proof" ("head … does not unify with the target"),
  as §6.11 says it must. Fixed, and all `lab` branches now use `pure`.
- **Lean API checks.** `And.intro`, `Or.inl`, `Or.inr`, `Exists.intro.{u}` (`{α : Sort u}
  {p : α → Prop} (w : α) (h : p w)`), `Iff.intro`, `True.intro`, `And.left`, `And.right`,
  `Iff.mp`, `Iff.mpr`, `mkArrow` (now in `CoreM`), `Expr.isAppOfArity`,
  `Meta.saveState`/`SavedState.restore` all as expected. `∃ x, …` elaborates to a literal
  `fun`.
- **Regression (end of milestone 3, full `Test/run_all.sh` run, exit 0):** L5–L8 succeed
  with their spec node counts, and each fails with one node fewer with the exact "no proof
  with at most N−1 nodes" message (`#guard_msgs`), so the counts are minimal. F1 fails with
  "no proof with at most 6 nodes exists in the class" (`#guard_msgs`) and the verbatim
  `fail_if_success` form. Every milestone 0–2 test still passes: M0 902/902, M1 17/17
  (T1–T9 exact minimal N, 78 prototype sizes, differential 7,500 comparisons / 0
  mismatches, both mutations fire), M2 L1–L4 with minimality, F4, G1, G2, R1–R4 (R2
  updated per amendment 2, R2b added).

## Milestone 4: typing clause and universe levels

- **Typing clause (SPEC §6.8).** For each kept grounding candidate `o` of a term variable
  `b` at node α: `sv ⇒ L(type of b at α) = L(type of o)`. Type templates are instantiated
  per node as new objects (`Obj.trigid`, owned by a variable or a template position;
  variable leaves are the slots of the owner's frame, closed subterms are ground objects).
  They are active with their owner, take part in decomposition, the occurs check and
  escape sets, and are never candidates. Ground terms that occur only in type templates
  get idx codes but are never candidates. A pair is decided statically when both types
  are closed (unless `staticTyping` is off, in which case the clause compares the two
  constant labels, with the same result). A pair with an unknown type gets no typing
  clause.
- **When type templates are encoded.** Only if some known type is not closed, or the
  static filter is off. Otherwise every pair is decided statically and the templates
  would only widen the tables. L1 therefore has the same size before and after:

  | Test | before (typing clause off) | after |
  | --- | --- | --- |
  | L1 (N = 5) | 1,365 variables / 19,590 clauses | 1,365 / 19,590 |
  | E1 `n = n` by `Eq.refl` (N = 1) | 46 / 147 | 61 / 212 |

  "Before" is the option `solve_by_sat.typingClause false`, with the static filter on
  (the milestone 3 encoding plus level variables, which `Eq.refl` needs).
- **Universe levels (§4.3, §4.4).** The universe parameters of a constant in `H` are
  static variables of kind `level`, fresh for every clause made from it (one per split
  path). Level variables have only level candidates (non-open rigid level objects and
  ground level terms) and no typing clause; term variables never get level candidates.
  The decoder records the level metavariables of `mkConstWithFreshMVarLevels` against
  these slots and grounds any left open from the model, like term variables. Universe
  parameters of the goal stay constants.
- **Rank and idx widths with type objects.** idx counts the objects actually built
  (`rigid + type rigid + ground + N·E + 1`; for an untyped forest this equals the
  prototype's `N·T + ground + N·E + 1`). The rank bound adds, per goal and per clause, the
  rigid positions of the type templates attached to it (its variables' and positions'
  types): `RB = clog2(N·(rt + rh) + gh + 2)`, with `gh` over all ground terms, those of
  type templates included. The `open` bit also considers type templates.
- **Requirement 2, unknown types.** A candidate or variable whose type template is unknown
  gets no typing clause (the candidate is kept). If the decoder then cannot assign the
  grounding, it reports "solve_by_sat: documented limitation (NOTES.md, milestone 4): the
  model grounds `b` at node α to a candidate whose type, or the variable's type, is
  unknown to the encoder, so no typing clause applied to the pair; Lean rejects it: …"
  with the skeleton, and not "decoder failed (bug)". In this fragment I found no
  statement that produces an unknown type. The type of a closed subterm is closed, open
  positions are never candidates, proofs in types become `⟨proof⟩`, and `let` is inlined
  by preprocessing. So test U1 forces the path with the testing option
  `solve_by_sat.forgetTypes` (every type unknown) on G2 and checks the message prefix.
- **Requirement 3, label allocation.** `Encode.lab` counts fresh allocations per object.
  `test_m4` builds a typed forest with term and level slots, rigid term and rigid level
  objects, ground term and ground level objects, and a type-template object, at N = 1, 2, 3.
  It requires every object to be allocated exactly once, cached, and of width `W`.
  Reintroducing the milestone 1/3 bug (`return` in one branch of `lab`) on a copy makes it
  fail ("allocated 4 times …").
- **Requirement 4, binders in the differential test.** `Reference` unifies de Bruijn terms
  first-order (`bvar:i` is a constant) and accepts a proof only if every clause variable's
  fully resolved value is closed. The generator gets a `binders` mode that adds
  `lam(T, body)` and `bvar:i` leaves under binders; the default mode draws exactly the
  same random stream as before. Result: 7,500 comparisons, 2,346 provable, 0 mismatches,
  115 forests with smallest proof ≥ 2, 770 of 1,500 forests contain a bound variable.
  Mutation: with the `open` bit off (`EncodeOptions.openBit := false`) mismatches appear
  (e.g. seed 1472 N 2: reference false, SAT true).
- **Tests changed.** M2 R4: `congrArg` is now compiled, so it is rejected for the reason
  SPEC §2.1 gives ("the clause variable f#8 is applied to arguments in f a₁: not first
  order") instead of the milestone 2 "milestone 4" message. M2 G2 without the static
  filter: it now expects the exact "no proof" message, where in milestone 2 it expected a
  decoder failure.
- **Lean API checks.** `Eq.refl : ∀ {α : Sort u_1} (a : α), a = a` (one universe
  parameter, as the spec assumes). `isLevelMVarAssigned`, `isLevelDefEq`,
  `instantiateLevelMVars`, `Level.mvarId!` exist as expected. `#guard_msgs` has no
  substring mode in 4.36, so U1 uses a small `expect_error_with` tactic defined in the
  test file.
- **Note on the baseline run.** A baseline full run started at the beginning of this
  milestone overlapped with the first compiler edit, so its M2 result is not a clean
  milestone 3 baseline (R4 saw the new `congrArg` message). The milestone 3 Regression
  line above cites the full run at the end of milestone 3 instead.
- **Regression (end of milestone 4, full `Test/run_all.sh` run, exit 0):** E1, E2, E3 succeed
  with their node counts and E1/E3 fail with one node fewer (`#guard_msgs`); F2 and F3 fail
  with the exact "no proof with at most 6 nodes" message; G2 with the static filter off
  gives "no proof"; U1 gives the documented-limitation message. Every milestone 0–3 test
  still passes: M0 902/902; M1 19/19 (T1–T9 exact minimal N, 78 prototype sizes,
  differential 7,500 / 0 mismatches, binder differential 7,500 / 0 mismatches, scope,
  occurs and open-bit mutations fire); test_m4 4/4; M2 L1–L4 with minimality, F4, G1, G2,
  R1–R4; M3 L5–L8 with minimality, F1, A1–A4.
- **The milestone 2 ill-typed case is test E3** in `Test/M4Lean.lean`:
  `theorem E3 (T : Type) (P0 : Prop) (t : T) (Q : T → Prop) (h : ∀ (S : Type) (y : S), P0) : P0`
  with `solve_by_sat [] (nodes := 1)`. It succeeds in 1 node, and `#guard_msgs` on
  `#print E3` checks that the proof term is exactly `fun T P0 t Q h => h T t`. With
  `(nodes := 0)` it fails with "no proof with at most 0 nodes".

## Between milestones 4 and 5

- **(a) Static filter off, whole Lean suite.** `Test/M2.lean`, `Test/M3.lean` and
  `Test/M4Lean.lean` were run with `lake env lean -Dweak.solve_by_sat.staticTyping=false`
  and compared with the default run, after masking only the CNF sizes in the verbose
  lines. The outputs are identical: exit codes, every `#guard_msgs` message, every
  decoded skeleton and every printed proof term. The sizes do differ (the option took
  effect), e.g. L1 1,365 / 19,590 by default against 1,465 / 21,410 with the filter off.
  The static filter is therefore an optimisation only, on this suite.
- **(b) Universe levels are normalised in preprocessing.** `Level.normalize` exists in
  4.36 (`Level → Level`). It sorts the arguments of `max` (parameters by name), absorbs
  subsumed terms (`max (u+1) (max v u)` → `max (u+1) v`), turns `imax u (v+1)` into a `max`,
  and pushes `succ` inside `max`. `preprocess` applies it to every level
  (`Expr.replaceLevel`). The decoder must reproduce the compiled template exactly, so
  for a constant it preprocesses the constant's type with its own parameter names first
  and only then instantiates the parameters with fresh level metavariables (normalising
  after instantiation could order `max` arguments by metavariable id instead).
  Test N1 (`Test/M5.lean`): `theorem maxL (f : Sort (max u v) → Sort u) : f = f` proves
  `(f : Sort (max v u) → Sort u) : f = f` in 1 node. With normalisation removed (checked
  on a copy) the same call gives "no proof with at most 1 nodes": without it,
  `max ?u ?v = max v u` forces `?u := v` while `Sort ?u = Sort u` forces `?u := u`.
  Limitation: normalisation gives each statement a canonical form separately; it does
  not decide equalities such as `max ?a ?b = max u v` modulo commutativity when the
  orders of the lemma's and the goal's parameter names disagree. Matching stays
  syntactic on normalised levels.

## Milestone 5: built arguments (SPEC §6.9)

- **Data clauses.** A constant of `H` whose type is not a proposition is a data clause,
  unless its result type is a Sort (a type former such as `Nat`, which is rejected:
  "neither a proof nor a data constant"). An eigenvariable is a data clause when its type
  is a function type whose result is neither a proposition nor a Sort (e.g.
  `f : Nat → Int`). Non-Prop binders are clause variables, Prop binders are premises, and
  the head is the result type. The value template is the constant (with its universe
  parameters as level variables) or the eigenvariable applied to all its binders.
- **Deviation: a plain eigenvariable (no binders, e.g. `k : Nat`) is not a data clause.**
  It is already a grounding candidate (6.8), so a data node for it would only cost a
  node: any proof using one becomes a proof with one node fewer by grounding instead. The
  set of goals provable within N nodes is unchanged. Without this rule every goal with a
  `Nat` in its context (L1, L4, …) would have data clauses, and every CNF would grow.
- **Requirement 2: eigenvariable data clauses are local.** Such a clause is local to the
  goal position whose binder it is (`localOf`), so §6.3 applies unchanged:
  `cl ⇒ some u(β, γ)`, `u(β, γ) ∧ cl ⇒ gp(γ, g)`, `u(β, γ) ⇒ anc(γ, β)`, and the introducer
  link copies `Env` (which contains the eigenvariable itself) into the value. Tests E1–E3:
  `∀ f : Nat → Int, ∃ i : Int, True` builds `f Nat.zero` (4 nodes, minimal);
  `(∀ f : Nat → Int, True) ∧ ∃ i : Int, True` has no proof at 6 nodes, because `f` lives
  only in the left branch.
- **Requirement 1: data positions.** A clause variable gets a data position only if its
  type is not a proposition, not a function type (syntactic `∀`) and not a Sort; its type
  compiles as an atom (a clause-variable head, e.g. `y : S`, gets none); and the type's
  head symbol is the head symbol of some data clause (a position that no data clause can
  match would only add clauses). Compilation runs in two passes: pass 1 finds the data
  clauses, and only if there is at least one does pass 2 add data positions. With no data
  clause every earlier CNF is unchanged. Checked: the M1 prototype sizes, and every
  verbose size in Test/M2–M4, are identical except A4a (`g : Nat → Int` is now a data
  clause; 783 / 5,720 → 1,146 / 10,243, same proof).
- **Encoding.** Data positions are optional child indices after the premises: at most one
  child, none required, and `cl ∧ y(α, β, k) ⇒ gp(β, data position)`. The parent link
  (6.6) covers these indices too. Matching (6.4) adds the static filter (proof clauses
  only at proposition positions, data clauses only at data positions) and, for a data
  clause on a data position, `gp ∧ cl ⇒ L(β, goal, b) = L(value at β)`. The value is a
  per-node object (`Obj.value`), active only when the node applies the clause, even if
  closed. Its non-ground subterms are per-node too, and its ground subterms are shared
  ground objects (grounding candidates, like those of any template). Value positions
  carry type templates for the typing clause.
- **Requirement 3: groundness through a data child.** Value objects are grounding
  candidates. `test_m5` checks a forest where `w` is determined by nothing and no term of
  its type occurs: there is no proof with 2 nodes, and with 3 nodes
  (`ex(p, w:=z)`) the true groundness witness of `w` is the value object of its data
  child (`Obj.value 2 2 #[] z0`). Without the data clause there is no proof at 6 nodes.
- **Bug found by the decoder.** The parent link initially covered premise indices only,
  so a data child's copy of the variable it builds was unconstrained. `∃ n : Nat, n = 1`
  then became "provable" with a chain of four `Nat.succ` nodes, and the decoder refused it
  (`Nat.succ ?n` against `0`). Fixed by linking every child index. Lean's `isDefEq` solved
  `Nat.succ ?n =?= 1` with `?n := 0` (literal offset unification), which is stronger than
  the encoder's syntactic matching. That is harmless because models are syntactically
  consistent.
- **Decoder.** `replayData` builds the data clause's value on the metavariable of the
  variable being built: result type `isDefEq` the variable's type (reducible), then value
  `isDefEq` the variable. A grounding candidate that is a value object reads the node's
  built value.
- **Spec conflict, numeral test (requirement 4, last item).** `∃ n : Nat, n = 1` with
  [Nat.succ, Nat.zero, Eq.refl] does not give "no proof": it has the 2-node proof
  `Exists.intro 1 (Eq.refl 1)`, also with [Eq.refl] alone. `Eq.refl` forces the witness to
  equal `1`, and `1` occurs in the statement, so it is a determined argument (SPEC §2.2),
  as in L7. I did not change the encoder to force the expected answer. The test is kept
  verbatim in `Test/M5Pending.lean` (not in `run_all.sh`, currently failing) pending a
  decision.
- **Numeral limitation.** `∃ n : Nat, Nat.succ n = 1` is true (`⟨0, rfl⟩`), but has no
  proof at 6 nodes with [Nat.succ, Nat.zero, Eq.refl] (test D6). `Nat.succ ?n` never
  matches the numeral `1`, which is `OfNat.ofNat Nat 1 (instOfNatNat 1)`, and no unfolding
  or literal arithmetic is done (SPEC §2.4, "Unfolding and computation").
- **Requirement 5: Reference and the differential test.** `Reference` now proves data
  positions with data clauses (unifying the built variable with the value), applies the
  static filter, treats data children as optional, and implements groundness (6.8,
  untyped). The candidates are the instantiated rigid template positions of the nodes of
  the proof (targets, heads, values), the forest's ground subterms, and the
  eigenvariables of the nodes of the proof. A variable that unification leaves open is
  equated with each candidate in turn (the encoder may choose any). Sanity check: with
  groundness, `Reference` gives the expected minimal N on T1, T4, T4b, T5 and T6b. The
  data generator adds data types `N`/`M`, data constants `z : N := z0` (always) and,
  randomly, `s : N → N`, `m : N → M`, `w : M`, typed clause variables, data positions by
  the compiler's rule, and sometimes `N` as a nullary proposition. Result, groundness on
  in both: 15,000 comparisons (3,000 seeds × N ≤ 5), 3,854 provable, 0 mismatches, 191
  forests with smallest proof ≥ 2, 447 SAT proofs that use a data node. Mutation: with
  the 6.9 static filter off (`EncodeOptions.dataFilter := false`) mismatches appear (e.g.
  seed 68 N 1: a data clause closes the proposition `N`). The default is 3,000 seeds
  because groundness makes deep proofs rarer than in M1's 1,500.
- **Requirement 6, sizes.** D1 `∃ n : Nat, n ≤ n` (N = 3): 288 variables / 1,259 clauses.
  D3 `(q : ∀ m, Q (Nat.succ m)) : ∃ n, Q n` (N = 3): 1,155 variables / 4,793 clauses.
- **Tests changed.** M2: `solve_by_sat [Nat.zero]` on `True` used to be rejected
  ("data constants are milestone 5"); it now succeeds. The rejection test now uses the
  type former `Nat`.
- **Lean API checks.** `Int.ofNat : Nat → Int`, `Nat.succ : Nat → Nat`, `Nat.zero : Nat`,
  `Level.normalize`, `Expr.replaceLevel`, `mkFreshLevelMVar`,
  `Expr.instantiateLevelParams` as expected.
- **Environment.** Lake builds sometimes fail with "resource exhausted (error code: 12,
  not enough memory)" when spawning `lean` (no swap, about 3.8 GB available). This is very
  likely the cause of the earlier intermittent "build failed" (milestones 2 and 3). A
  retry succeeds.
- **Regression (end of milestone 5, full `Test/run_all.sh` run, exit 0):** D1–D4 and E1, E3
  succeed with their node counts and each success fails with one node fewer
  (`#guard_msgs`); D2 with [], D5, D6 and E2 give the exact "no proof" message; N1
  succeeds. Every milestone 0–4 test still passes: M0 902/902; M1 19/19 (T1–T9,
  prototype sizes, both differentials with 0 mismatches, scope, occurs and open-bit
  mutations fire); test_m4 4/4; test_m5 10/10; Test/M2, M3, M4Lean with no errors (M2's
  data-constant test updated as above). Test/M5Pending.lean is excluded and fails as
  described.
- **Numeral test resolved (after milestone 5 acceptance).** The expectation was revised:
  `∃ n : Nat, n = 1` with [Eq.refl] is a success test, test D7 in `Test/M5Lean.lean`
  (2 nodes, `Exists.intro 1 (Eq.refl 1)`, and "no proof with at most 1 nodes"), run by
  `run_all.sh`; `Test/M5Pending.lean` is removed. **D6 is the numeral limitation test:**
  `∃ n : Nat, Nat.succ n = 1` is true (`⟨0, rfl⟩`) but has no proof in the class.

## Milestone 6: refinements (SPEC §6.10) and the ladder at-most-one

- **Flags (requirement 1).** `EncodeOptions` has one flag per refinement: `symmetry`,
  `pairPruning`, `candidatePruning`, `framePruning`, `ladderAmo`. All default to true.
  `EncodeOptions.config` maps the names `all`, `none`, `symmetry`, `pair`, `candidate`,
  `frame` and `ladder` to option sets: `none` is everything off, and a single name turns on
  that refinement alone. `test_m1` and `test_m5` take the config as their third argument,
  and `Test/refinements.sh` runs both with each refinement alone. In Lean the option
  `solve_by_sat.refinements` (default true) switches all five off. The prototype size
  cross-check in M1 runs with `EncodeOptions.allOff { protoRank := true }`, so it still
  compares against enc.py byte for byte in size.
- **Ladder AMO (`CNF.amoLadder`).** The ladder uses auxiliaries `s₁ … s_{n−1}`, where `sᵢ`
  means one of `x₁ … xᵢ` is true. Its clauses are `xᵢ ⇒ sᵢ`, `sᵢ₋₁ ⇒ sᵢ` and
  `xᵢ ⇒ ¬sᵢ₋₁`: 3n − 4 clauses and n − 1 auxiliaries. It is used for 6 or more literals;
  below 6 the pairwise encoding has no more clauses and needs no auxiliaries. M0's gadget
  check now includes the ladder: for every assignment of the original variables it tests
  "some extension satisfies the gadget ⇔ at most one is true", counting a repeated literal
  twice. During development a deliberately broken ladder (one wrong index) made this check
  fail on 42 instances.
- **Symmetry breaking (requirement 4): breadth-first numbering.** For every β in
  1 … N − 2 there is the clause `¬y(a, β, k) ∨ ¬y(a′, β+1, k′)` whenever
  (a′, k′) <lex (a, k). Here `y(a, β, k)` says node β is child k of node a. Consecutive
  nodes therefore have nondecreasing (parent, child index), which is the BFS order.
  *Completeness:* the nodes of any proof tree can be renumbered in BFS order (root 0,
  then by parent number, then by child index). Parents still get smaller numbers than
  their children, so the tree-shape family of 6.2 holds. The renumbering changes no
  matching, link or scope fact, so it maps every model to one that also satisfies the
  symmetry clauses.
  *Changed proof terms (node counts unchanged):*
  - forest T1: `le_trans(h1, le_trans(h2, h3))` became `le_trans(le_trans(h1, h2), h3)`,
    5 nodes. Test unchanged, since it checks only the node count.
  - forest T2b: now `m(fun ha => bb(ha), a)`, 4 nodes. Test unchanged.
  - Lean L1: now `Nat.le_trans (Nat.le_trans h1 h2) h3`, 5 nodes. No test prints this
    term, so no `#guard_msgs` changed.
  No other printed proof changed. All `#print` guards in M2–M5Lean are identical with
  refinements on and off.
- **Pair pruning.** For a pair of objects whose static templates (the atom, type or value
  at that position, from `tmplOf`) do not unify after renaming apart
  (`Term.unifiableApart`), the encoder adds only the clause "their idx bits differ". It
  skips the label-equality and decomposition clauses for that pair. The pair is not simply
  dropped: dropping it would let the solver give two non-unifiable objects the same index,
  and that is unsound. The idx width is unchanged and still at least the number of
  classes, so distinct classes can always get distinct indices.
- **Candidate pruning.** In groundness (6.8), a candidate whose type template does not
  unify with the variable's type template (after renaming apart) is skipped. The pruning
  applies only when that pair's typing is not already decided statically.
- **Why pair and candidate pruning never remove a real proof (requirement 3).** Take a
  real proof and the instance values it assigns: every template variable gets a concrete
  term. Two objects share an index in a model only when their values in that proof are
  equal. The two values are instances of their static templates, each under its own
  substitution. With the variables renamed apart, the union of the two substitutions is a
  single substitution that makes the two templates equal, so the templates unify apart.
  By contraposition, templates that do not unify apart are never equal in any proof, and
  "idx differs" excludes no proof.
  The same argument covers candidates. A proof grounds a variable to a term whose type
  equals the variable's type, both instances of their type templates. So the candidate's
  type template and the variable's type template unify apart. A candidate that fails this
  test can never be the witness of a proof.
  Renaming apart matters: two templates may share a variable name by accident, and
  without renaming their unification would be too strict. It is only an over-
  approximation that may keep useless pairs, never one that prunes needed ones.
- **Frame pruning (requirement 2).** `Forest.varsBelow` is a fixpoint that computes, for
  each goal position and each clause, the variables occurring anywhere below it. That
  covers targets, data variables, eigenvariable types, target types, local clauses with
  their heads, values, variable types, head types and value types, then recursively the
  premise and data-position goals. A variable is linked into a child (6.6 parent link)
  only if it is in `belowG[child]`. The introducer link uses `belowC[c]`. Soundness: a
  variable absent from the whole subforest cannot affect any constraint there, so its
  link equalities only fix bits nobody reads.
- **Acceptance with all refinements on (requirement 5).** Every milestone 0–5 test gives
  the same answer and minimal node count. Differentials with all on: plain 7,500 / 0
  mismatches, binders 7,500 / 0, data 15,000 / 0. Each refinement alone
  (`Test/refinements.sh`) also gives 0 mismatches in all three differentials, and every
  mutation check still fires. The Lean suite with `-Dweak.solve_by_sat.refinements=false`
  gives the same answers and messages.
- **SPEC §7.3 table.** The table is reproduced exactly (all 9 cells, e.g. 9 lemmas N = 12:
  571,956 variables / 5,354,456 clauses) only if all monotonicity lemmas share the symbol
  `s` (`le (s m) (s n)`). SPEC does not say this; distinct symbols give smaller numbers.
  The prototype figures use the prototype's rank width (`proto` config). The "before"
  rows below use this implementation's rank width (milestone 2), hence fewer variables.
- **Benchmark (requirement 6).** Produced by `Test/bench.py`, which drives the `bench`
  executable. Peak memory comes from `os.wait4`, because `/usr/bin/time` is absent.
  "Before" = all refinements off, "after" = all on. Encoder peak memory includes the Lean
  runtime: about 100 MB for forests, about 430 MB for L1 and D3, which import `Init`.

  | instance | N | | vars | clauses | encode ms | encoder MB | solve s | solver MB |
  | --- | --- | --- | --- | --- | --- | --- | --- | --- |
  | §7.3, 1 lemma | 5 | before | 1,225 | 16,910 | 5 | 105 | 0.01 | 16 |
  | | | after | 1,237 | 14,283 | 5 | 101 | 0.01 | 16 |
  | §7.3, 1 lemma | 8 | before | 2,744 | 52,800 | 17 | 103 | 0.04 | 16 |
  | | | after | 2,829 | 44,119 | 14 | 103 | 0.01 | 16 |
  | §7.3, 1 lemma | 12 | before | 5,460 | 141,128 | 45 | 113 | 0.40 | 31 |
  | | | after | 5,723 | 116,999 | 36 | 109 | 0.03 | 17 |
  | §7.3, 5 lemmas | 5 | before | 19,215 | 193,350 | 61 | 120 | 0.07 | 25 |
  | | | after | 19,292 | 189,563 | 60 | 119 | 0.06 | 25 |
  | §7.3, 5 lemmas | 8 | before | 57,912 | 620,176 | 192 | 161 | 0.23 | 74 |
  | | | after | 58,101 | 608,135 | 187 | 161 | 0.28 | 77 |
  | §7.3, 5 lemmas | 12 | before | 150,636 | 1,681,688 | 514 | 281 | 1.00 | 199 |
  | | | after | 151,055 | 1,649,015 | 508 | 280 | 0.86 | 196 |
  | §7.3, 9 lemmas | 5 | before | 69,125 | 618,190 | 194 | 161 | 0.24 | 74 |
  | | | after | 69,242 | 613,943 | 195 | 160 | 0.24 | 74 |
  | §7.3, 9 lemmas | 8 | before | 215,240 | 1,978,320 | 722 | 297 | 0.93 | 214 |
  | | | after | 215,493 | 1,965,351 | 604 | 305 | 1.04 | 230 |
  | §7.3, 9 lemmas | 12 | before | 552,684 | 5,159,936 | 1,575 | 596 | 3.48 | 621 |
  | | | after | 553,199 | 5,126,687 | 1,565 | 597 | 3.27 | 619 |
  | L1 | 5 | before | 1,365 | 19,590 | 6 | 431 | 0.01 | 26 |
  | | | after | 1,377 | 16,523 | 5 | 431 | 0.01 | 26 |
  | D3 | 3 | before | 1,155 | 4,793 | 1 | 427 | 0.00 | 26 |
  | | | after | 1,155 | 4,602 | 1 | 427 | 0.00 | 26 |

  All instances are SAT. Variables rise slightly because of the ladder auxiliaries.
  *Where the gains are and are not.* The per-family clause counts (bench forest, measured)
  explain the gap.
  - 1 lemma, N = 12: links drop 53,280 → 29,280 (frame pruning) and tree shape
    2,213 → 1,474. Symmetry adds 715 clauses but cuts solve time 0.40 s → 0.03 s.
  - 9 lemmas, N = 8: groundness (1,104,280) and decomposition (723,392) are 92% of the
    clauses, and neither changes. Candidate pruning needs type templates, and the §7.3
    forest is untyped. Pair pruning finds nothing to prune, because every head is
    `le(_, _)` or `le(s _, s _)` with the shared `s`, so all templates unify apart.
  The refinements therefore do not change how §7.3 scales with the number of lemmas. On
  that forest, groundness and decomposition dominate.
- **Lean API checks.** No new Lean API names in this milestone. The refinements are pure
  encoder code.
- **Regression (end of milestone 6, full `Test/run_all.sh` with all refinements on,
  exit 0):** every milestone 0–5 test passes with the same answer and minimal node count.
  - M0: 902/902, including the ladder gadgets.
  - M1: 19/19. T1–T9 are minimal and the prototype sizes match with refinements off. The
    plain and binders differentials have 0 mismatches, and the scope, occurs and open-bit
    mutations fire.
  - test_m4: passes. test_m5: 10/10 (data differential 0 mismatches, data-filter mutation
    fires).
  - Test/M2, M3, M4Lean and M5Lean: no errors, with all `#guard_msgs` unchanged.
  - Each refinement alone: 0 mismatches in all three differentials.

## Milestone 7: evaluation (EVAL_PLAN.md)

The plan was read from `~/Downloads/EVAL_PLAN.md`. The copy at the repo root had been
moved to the Trash (identical md5).

### Pre-registration (fixed before the first run; constants in `Test/EvalCommon.lean`)

- **Source.** `Init` + `Std` of Lean 4.36.0. Measured import cost, peak RSS: `Init`
  456 MB, `Init`+`Std` 713 MB (668 / 1,167 modules, 79,778 theorems). Std fits, so both
  are used. Std does not import `Lean`.
- **Tier A filters, applied in order.** A theorem is dropped if:
  1. it is not a theorem, or its type is not a proposition;
  2. it has an internal auxiliary name: after stripping the `_private.…` prefix, some name
     component starts with `_` (`_proof_N`, `_simp_N_N`, `_auxLemma`, `_unary`, …);
  3. it is an equation lemma: `Meta.isEqnThm`, or last component `eq_N` / `eq_def` /
     `eq_unfold`;
  4. it is matcher-derived (some prefix of the name is a matcher), or a recursor;
  5. *(decision, beyond the plan's list)* it is compiler-generated: last component one of
     `inj`, `injEq`, `sizeOf_spec`, `congr_simp`, `induct`, `induct_unfolding`,
     `mutual_induct`, `fun_cases`, `fun_cases_unfolding`, `splitter`. These are
     auxiliary in the plan's sense, though not named in it. Names users also write, such
     as `ext`, `ext_iff`, `eta` and `elim`, are kept.

  *Decision:* private theorems with an ordinary name are user-written lemmas, so they are
  kept as goals and as H constants. The plan's "internal names" is read as names with an
  internal component.
- **Tier A sample.** 3,000, seed 70001 (partial Fisher–Yates with the splitmix64 of
  `Test/Util.lean`), over the remaining theorems in name order.
- **Oracle H (§2.3), in order.** A constant is dropped if it is:
  - a built-in rule;
  - auxiliary (rule 2 above, a matcher or under one, a recursor, `casesOn`/`recOn`/
    `brecOn`, `noConfusion`);
  - an instance (`Meta.isInstance`).

  Every constant whose type is a proposition is kept as `proof`. Any other constant is
  kept as `data` unless it is a type former (`isTypeFormerType`).
  *Deviation (fixed after inspecting the first extraction, before any coverage run):* the
  plan keeps "a theorem or axiom whose type is a proposition". Read literally, that drops
  the constructors of inductive propositions (`Eq.refl` 1,314 uses, `HEq.refl`,
  `Nonempty.intro`, `WF.*`) and Prop-typed definitions (`rfl`, 393 uses). These are the
  tactic's own test lemmas, so all proof constants are kept. The first version also
  mislabelled the axiom `Classical.choice : Nonempty α → α`, which is a data constant by
  SPEC 2.1.
  *Decision:* "the constants in its proof term" looks through internal auxiliary theorems
  (`_proof_N`, `_simp_N`, …). The elaborator abstracts these out of the proof, so they are
  part of it; without this, many oracle Hs would be nearly empty. The same expanded set is
  used to detect elimination constants. The auxiliary constants themselves are then
  dropped by the filter.
- **Elimination constants.** A recursor, an auxiliary recursor (`casesOn`, `recOn`,
  `brecOn`), a matcher, `Eq.mpr`, `Eq.rec`, `Eq.ndrec`, `Eq.subst`, `False.elim`,
  `absurd`.
- **Tier B.**
  - 1,000 theorems sampled from the Tier A sample, seed 70002.
  - Walk: λ-bodies (binders entered as local declarations), `let` (zeta: the value is
    walked, then the body with the value substituted), application heads and arguments,
    `mdata`, `proj`. Binder types are not walked. The visit budget is 20,000 nodes per
    theorem; a cut walk keeps the goals found so far, and cuts are counted.
  - A goal is a proof-valued application with at least one argument whose head is a
    constant or a local hypothesis. It is stored closed over its enclosing binders
    (`∀ ctx, T`) as (theorem, position in walk order). The harness rebuilds it with the
    same walker.
  - Dedupe by (closed goal type up to α-equivalence, H): first within the theorem, then
    against goals already taken from earlier theorems (name order). The per-theorem cap is
    10 (seeded sample, stream seed 70003); the total cap is 3,000 (seed 70004).
  - Sanity check: `isDefEq (inferType (fun ctx => e)) (∀ ctx, T)`.
  - Node estimate: proof-valued spines headed by a constant or a local hypothesis inside
    the oracle term.
- **Heartbeats** for corpus MetaM work: 400,000 (`maxHeartbeats`).
- **Coverage limits (§3, §5), fixed now.**
  - Nmax = 10.
  - Solver: CaDiCaL `-t 20` (wall-clock seconds; `cadical --help` in 2.1.2: `-t <sec>  set
    wall clock time limit`).
  - 120 s wall time per goal; each shard process under `ulimit -v` 2.5 GB.
  - The baseline heartbeat budget will be fixed in 7b, before the pilot.
- **Lean API checks (4.36.0).**
  - `Expr.getUsedConstants : Expr → Array Name`, `Meta.isInstance : Name → CoreM Bool`,
    `Meta.isEqnThm : Name → CoreM Bool`, `isMatcherCore`, `isRecCore`, `isAuxRecursor`,
    `isCasesOnRecursor`, `isNoConfusion`, `privateToUserName?`, `Expr.eqv` (the `BEq Expr`
    instance) all exist as expected.
  - `solve_by_elim`'s configuration is `Lean.Meta.SolveByElim.SolveByElimConfig`. Its depth
    is `maxDepth` (default 6 there, 50 in `ApplyRulesConfig`), and it also has `symm`,
    `exfalso`, `intro`, `constructor` and `backtracking` (all default true).
  - `exact?` and `apply?` are `Lean.Meta.LibrarySearch.librarySearch`.
  - `maxHeartbeats` is a field of `Core.Context.Cold`, not of `Core.Context`; it is still
    settable as `{ maxHeartbeats := … }`.
  - `importModules (loadExts := true)` needs `enableInitializersExecution` (unsafe) first.
- **Deviation: memory cap by cgroup, not `ulimit -v`.** `ulimit -v` limits address
  space, and the import reserves more than 4 GB of it for 707 MB of RSS (mapped `.olean`
  files, thread stacks). Under `ulimit -v` 2.5, 3 or 4 GB the process dies at start
  ("failed to create thread"); at 6 GB it runs. The cap therefore uses a user cgroup:
  `systemd-run --user --scope -p MemoryMax=2500M -p MemorySwapMax=0`, which limits
  resident memory (checked: a 600 MB allocation under `MemoryMax=300M` is killed). The
  2.5 GB figure is unchanged.

### 7a: corpus extraction (results)

`lake exe eval_corpus extract eval`, under the cgroup cap: 15 s, 778 MB peak. Two runs
give byte-identical `corpus_A.jsonl`, `corpus_B.jsonl` and `corpus_stats.txt`.

- **Tier A.** 117,002 constants in `Init`+`Std`. Dropped:
  - not a theorem: 37,224
  - internal auxiliary name: 22,888
  - equation lemma: 5,331
  - compiler-generated: 3,275
  - matcher-derived: 272

  48,012 remain, from which a sample of 3,000 is drawn. Of these, 1,176 (39%) have proofs
  that use an elimination constant.
- **Tier B.** 1,000 theorems; 13 walks cut at the budget; 0 walk errors. There are
  28,189 candidates. Dropped:
  - duplicates within a theorem: 14,217
  - duplicates of earlier theorems' goals: 22
  - over the per-theorem cap: 8,049

  5,901 goals from 993 theorems remain, giving a sample of 3,000. Of these, 452 have
  oracle terms that use an elimination constant. Sanity check failures: **0 / 3,000**.
  Node estimate: 1 for 668 goals, 2–10 for 1,689, over 10 for 643.
- **Oracle H.**
  - Tier A: 42,923 constants kept. Dropped: type formers 20,635, instances 11,276,
    auxiliary 3,248, built-in rules 663. 37 goals have an empty H.
  - Tier B: 27,707 kept. Dropped: type formers 17,929, instances 9,585, auxiliary 1,543,
    built-in rules 203. 23 goals have an empty H.
- **Observation (no action).** By §2.3's rule, function symbols of the statement such as
  `HAdd.hAdd`, `OfNat.ofNat` and `List.length` are kept as data constants, so they become
  data clauses. This enlarges H beyond the lemmas actually applied. The effect will show
  in 7b sizes.

### Pre-registration amendment (after 7a)

Follows EVAL_PLAN.md §10, which was added on 18 November 2026 after the 7a review and
before any coverage run. From here on the plan is read from the repo root copy (identical
to `~/Downloads/EVAL_PLAN(1).md`). §10.1 accepts the 7a deviations recorded above.

- **H_main (§10.2), implemented in `Eval.splitH`.**
  - Every proof constant is kept.
  - A data constant is kept only if it occurs (`getUsedConstants`) neither in the goal's
    closed type (Tier A: the theorem's type; Tier B: `∀ ctx, T`) nor in the type of any
    proof constant kept in that goal's H.
  - Each record also keeps the 7a set as `H_full`, plus `H_data_full` (its data
    constants) and `H_data_dropped` (data constants of `H_full` not in `H_main`).
  - The old field `H` is replaced by `H_main` and `H_full`. Main coverage runs use
    `H_main`; the R1b side run (300 Tier B goals) uses `H_full`.
- **Self-reference assertion.** No goal may have its own declaration (Tier A) or source
  theorem (Tier B) in H; if one does, it is removed and the record is flagged
  `self_in_H`. **Hits: 0 in Tier A, 0 in Tier B.**
- **Regenerated under the cgroup cap.** 15.7 s, 779 MB peak. Two runs are byte-identical
  (`corpus_A` 853c14cb7ed3, `corpus_B` cad3bf0fd2f4, `corpus_stats` 57719e399207).
  The goal sets are unchanged from 7a: the same 3,000 + 3,000 ids, and `H_full` equals
  7a's `H` on every goal.
  *Decision:* Tier B dedupe stays on (goal, `H_full`), as in 7a, so the accepted goal set
  does not move. Dedupe on (goal, `H_main`) would merge 0 further goals.
- **Sizes (min / median / p90 / max).**

  | tier | set | all | proof | data |
  | --- | --- | --- | --- | --- |
  | A | H_full | 0 / 10 / 30 / 129 | 0 / 4 / 16 / 91 | 0 / 5 / 16 / 67 |
  | A | H_main | 0 / 6 / 19 / 98 | 0 / 4 / 16 / 91 | 0 / 1 / 3 / 24 |
  | B | H_full | 0 / 7 / 18 / 84 | 0 / 2 / 9 / 51 | 0 / 4 / 11 / 37 |
  | B | H_main | 0 / 2 / 10 / 56 | 0 / 2 / 9 / 51 | 0 / 0 / 2 / 21 |

- **Data constants dropped.**
  - Tier A: 2,625 of 3,000 goals lost data constants (16,185 of 20,232 dropped).
  - Tier B: 2,642 goals lost data constants (13,616 of 14,908 dropped).
  - Most often dropped (Tier A): `OfNat.ofNat` 976, `Bool.true` 650, `HAdd.hAdd` 486,
    `Array.size` 339, `Option.some` 335, `Bool.false` 304, `List.cons` 270, `HSub.hSub`
    267, `Decidable.decide` 245, `Option.none` 223, `Neg.neg` 217, `ite` 201, `List.nil`
    190, `Nat.cast` 182, `HMul.hMul` 165, `Subtype.val` 156, `Std.DHashMap.Raw.buckets`
    155, `BEq.beq` 138, `List.length` 136, `Ord.mk` 135.
  - Tier B is nearly the same, with `HAppend.hAppend` in place of `Ord.mk`.
  - Goals with an empty `H_main`: A 50, B 62. With an empty `H_full`: A 37, B 23.
- **Data constants kept.** At least one is kept in 1,615 Tier A goals and 619 Tier B goals.
  Examples:
  - `A/Array.all_map'`: `Array.mk`
  - `A/List.mapM_subtype`: `List.cons`, `List.nil`
  - `A/Std.TreeMap.minKey!_modify_eq_minKey!`: `Std.TreeMap.inner`
  - `A/Std.IterM.TerminationMeasures.Finite.rel_of_skip`: `Option.some`,
    `Std.IterStep.successor`
  - `A/…Option.any_dmap`: `Option.none`
- **Open point for review (no change made).** Most kept data constants are not witnesses.
  They are polymorphic combinators whose result type is a type variable, so SPEC 2.1
  calls them data: `id` (A 955, B 450), `Eq.mpr` (809 / 200), `Eq.mp` (304 / 158),
  `False.elim`, `dite`. Of the goals that keep any data constant, 660 / 1,615 (A) and
  392 / 619 (B) keep *only* such combinators (`id`, `Eq.mp`, `Eq.mpr`, `Eq.ndrec`,
  `Eq.rec`, `False.elim`, `absurd`, `cast`, `dite`, `ite`).
  - `id` usually comes from `show`/type ascriptions in the proof.
  - `Eq.mpr`, `False.elim` and the others are elimination constants, which 3.3 rule 3
    already catches.

  The rule of §10.2 was applied as written.

### 7b step 0: combinator rules of EVAL_PLAN §10.4 (corpus)

- **Implemented in `Eval.splitH`.** After the §10.2 data rule, `id` (transparent) and
  every elimination constant are removed from `H_main` and listed in `H_main_removed`
  with the reason (`id` or `elimination`).
  - Elimination constants here are those of §2.1, plus `Eq.mp`, `cast`, `dite` and `ite`
    when they survive the data rule. That is exactly when they are still in `H_main`
    after it, so an `ite` that occurs in the statement or in a kept lemma's type is never
    touched.
  - The four §10.4 constants are added to the record's `elim` list, and therefore to
    `uses_elim`.
  - `H_full` is unchanged: it is the 7a set used by R1b.
- **Compiler check.** Each of the 8 distinct constants removed in the corpus (`id`,
  `Eq.mpr`, `Eq.mp`, `False.elim`, `dite`, `absurd`, `ite`, `cast`), compiled alone with
  the goal `True`, is rejected, so the change affects classification only. **The compiler
  accepts none of them.** In every case the message is "the result type of `c` … has the
  clause variable … as its head symbol".
- **Regenerated under the cgroup cap.** 16.5 s, 777 MB peak. Two runs are byte-identical
  (`corpus_A` e108aab72d74, `corpus_B` 10a93687d7fe, `corpus_stats` a332af976598). Goal ids
  and `H_full` are unchanged.
- **Removed by §10.4.**
  - Tier A: 2,257 removals in 1,099 goals: `id` 955, `Eq.mpr` 809, `Eq.mp` 304, `dite` 91,
    `False.elim` 88, `absurd` 6, `ite` 2, `cast` 2.
  - Tier B: 871 removals in 546 goals: `id` 450, `Eq.mpr` 200, `Eq.mp` 158, `False.elim` 49,
    `dite` 14.
- **New `H_main` sizes (min / median / p90 / max).**

  | tier | all | proof | data |
  | --- | --- | --- | --- |
  | A | 0 / 5 / 17 / 94 (was 0 / 6 / 19 / 98) | 0 / 4 / 16 / 91 | 0 / 0 / 2 / 21 |
  | B | 0 / 2 / 10 / 53 (was 0 / 2 / 10 / 56) | 0 / 2 / 9 / 51 | 0 / 0 / 0 / 19 |

  - Goals keeping at least one data constant: A 955, B 227.
  - Goals with an empty `H_main`: A 51, B 66.
  - The most frequent data constants left are witness-like: `List.nil`,
    `Lean.Omega.LinearCombo.mk`, `Subtype.mk`, `Array.mk`, `…TreeMap.inner`,
    `Option.none`.
- **New elimination counts.**
  - Tier A: 1,269 (was 1,176). The 93 new ones are goals whose only elimination is one
    of the four §10.4 constants (`Eq.mp` 304 uses, `dite` 91, `ite` 2, `cast` 2).
  - Tier B: 534 (was 452), with 82 new (`Eq.mp` 158, `dite` 14).

### 7b: the coverage harness (EVAL_PLAN §3.1, §3.2, §5, §10.3, §10.4)

- **Files.**
  - `Test/EvalRun.lean` (`lake exe eval_run`): one process per shard.
  - `Test/eval_driver.py`: spec files, shards, cap, watchdog, crash records, resume.
  - `Test/EvalNamed.lean`: the SPEC 9.1 named tests as closed goals.
  - `Test/eval_pilot.py`: the pilot report and projection.
  - Spec files: `eval/specs_{named,pilot,full}.jsonl`. They are deterministic and contain
    120 pilot specs and 6,300 full-run specs (3,000 A, 3,000 B, 300 R1b).
- **The tactic is unchanged.** The harness calls the library's `compile`, `encode` (default
  `EncodeOptions`, as the tactic) and `decode`. Its only own code on that path is the solver
  call. That call writes the same DIMACS file and runs CaDiCaL with `-q -t <s>` through
  `Test/memrun.py`, which gives the solver's peak RSS. It parses the output with the
  library's `parseSolverOutput` and checks the model against every clause.
- **Per goal (§3.1).**
  1. `compile goal []`; on failure, `goal_rejected(reason)`.
  2. `compile goal [c]` for each c in H (`H_main`, or `H_full` for R1b), recording
     accepted and rejected constants with the message.
  3. `compile goal accepted`, then N = 1 … 10.
     - The loop has 120 s in total, and each solver call is limited to
       `min(20 s, remaining)`. It stops at the first timeout or memout.
     - SAT is decoded, checked with `isDefEq` and kernel-checked (`Kernel.Environment.addDecl`
       on a copy of the environment). A failure is a `decoder_bug` and stops the run (exit 3).
     - The documented-limitation message gives `limitation`.
  4. At the final N (also for `no_proof_le_Nmax`): variables, clauses, per-family counts,
     encode ms, solve s and solver peak MB. Each N's sizes and times are also logged.
- **Outcomes.** `proved(N)`, `no_proof_le_Nmax`, `timeout(N, solver|loop)`,
  `memout(N, solver|spawn)`, `limitation`, `goal_rejected`, `compile_error`,
  `crash(shard, oom|watchdog|signal|unknown)`. `decoder_bug`, `solver_error` and
  `harness_error` stop the run.
  *Decision:* `memout(N, spawn)` covers ENOMEM when spawning the solver near the cap. That
  is a resource limit, not a harness error, and it was seen in testing.
- **Baselines (§3.2, §10.3, §10.4).** Each runs from a fresh state (`saveState`/`restore`)
  with 200,000 heartbeats (`maxHeartbeats`, `withCurrHeartbeats`), with its wall time
  recorded. Tier B goals are run after `introNP nctx`, in the goal's context.
  - `solve_by_elim` reproduces `solve_by_elim [H]` exactly: `mkAssumptionSet` gives H plus
    the defaults `rfl`, `trivial`, `congrFun`, `congrArg` and the local hypotheses.
    Like-for-like is `{ maxDepth := 10, symm := false, exfalso := false }` (intro and
    constructor on); default is `{ maxDepth := 10 }`.
    *Decision:* the baselines get all of `H_main`, not only the constants our compiler
    accepts.
  - `exact?` / `apply?` are one call, since they are the same search in 4.36 (`intros`, then
    `librarySearch` with `solveByElim` depth 6, `star := true`, `all := false`). The result
    `none` means closed; `some []` is none; otherwise `exact?` has not closed and `apply?`
    is `partial`, with the suggestion count and the fewest remaining goals.
  - **`librarySearch` cannot exclude constants.** Candidates come from the discrimination
    tree; neither the `tactic` nor the `allowFailure` hook sees the lemma. So each closure
    is `closed_self` (the term mentions the goal's own declaration or source theorem) or
    `closed_other` (§10.4).
  - Heartbeat and recursion-depth exhaustion are outcomes (`heartbeats`, `max_rec_depth`).
    This needs `tryCatchRuntimeEx`: in 4.36 a plain `try … catch` in `MetaM` does not catch
    runtime exceptions. The first version missed this and stopped a test run with a
    harness error.
  - Warm-up: one untimed `librarySearch` on `True` per shard process, before its first
    goal; time and RSS go to `warmup.jsonl`. It costs about 0.6 s, with RSS 730 → 905 MB.
- **Crashes, watchdog, resume (§10.3, §10.4).**
  - Before each goal the shard appends a started marker, and before each N a progress
    marker `{key, N}`. A goal with markers and no result is `crash(shard, cause)` with
    `last_N` and `elapsed_s`, and the shard restarts on the remaining goals.
  - The cause is `watchdog` (the driver killed the shard after 300 s on one goal), `oom`
    (the run slice's `memory.events` `oom_kill` count rose), `signal N`, or `unknown` (a
    marker found when a new driver starts).
  - Results are appended one line at a time. A trailing partial line is dropped before
    every shard start, and a rerun skips every key with a result.
- **Memory incident (18 November, before the fixes below).** Two test runs overlapped. A
  test command was killed, but its driver's shard survived, and the next test started a
  second run. Two 2.5 GB-capped shards plus VS Code exhausted RAM: the journal shows a
  *global* OOM that killed VS Code's electron processes and the agent's shell, and the
  machine was restarted. No data was affected. Fixes:
  - one driver at a time (`eval/.driver.lock`, `flock`);
  - shards and the cgroup keeper get `PR_SET_PDEATHSIG = SIGKILL`, so they die with the
    driver;
  - *deviation from the 7a record:* the 2.5 GB cap is now on the whole per-run slice
    (`systemctl --user set-property --runtime evalrunPID.slice MemoryMax=2500M
    MemorySwapMax=0`), so shard, solver and keeper share one cap. Per-shard scopes remain
    inside it;
  - solver inputs go to `OUTDIR/tmp` on disk (`TMPDIR`), cleared after every shard: `/tmp`
    is a tmpfs, so files left by killed solvers would hold RAM. Lean's `createTempFile`
    follows `TMPDIR` (checked).
- **Acceptance before the pilot.**
  - **Named tests:** all 36 cases of L1 to D7 (including the two-part rows, G2 with the
    static filter off, and U1 with `forgetTypes`) give the test suite's result through the
    harness. Every `min k` is proved at exactly k; F1–F3, G2, A3a, D2b, D5 and D6 give
    `no_proof_le_Nmax` (no proof up to 10, so none at 6); F4 is proved at 5 (none at 4);
    U1 gives `limitation`.
  - **Resume:** 12 Tier A specs in shards of 5.
    - (a) SIGKILL to the shard alone, during goal 3: `crash(shard, signal 9)`, and the
      shard restarts.
    - (b) SIGKILL to the driver during goal 8: its shard died with it. The rerun recorded
      that goal as `crash(shard, unknown)` and finished the rest.
    - Result: 12 specs, 12 distinct started keys, 12 result lines, 0 missing, 0
      duplicated, 0 extra.
  - **Forced OOM:** `A/Array.mem_of_mem_erase` under a 1,200 MB cap gives
    `crash(shard, oom)` at `last_N` 6, after the warm-up (peak 903 MB). At the real 2,500 MB
    cap it also gives `crash(shard, oom)`, at N = 9 after 33 s. In the resume test, 8 of 12
    Tier A goals (|H_main| 8–9) ran out of memory at 2.5 GB.
- **Fixed before the pilot (pre-registered).**
  - Shard size 50.
  - R1b sample: 300 Tier B goals, `random.Random(70005).sample` over corpus order.
  - Pilot: 50 Tier A goals (seed 70006), 50 Tier B goals (seed 70007), and the first 20 of
    the R1b sample.
  - The limits are those above.
- **Pilot interruption: CaDiCaL's timeout output (spec check corrected).** At its `-t`
  limit, CaDiCaL 2.1.2 prints the *comment* line `c UNKNOWN` (not `s UNKNOWN`) and exits 0.
  This was checked with a 13-into-12 pigeonhole under `-t 1`, with and without `-q`. The
  harness looked for `s UNKNOWN`, so the first solver timeout of the pilot
  (`main:B/UInt16.sizeOf/1`, 20.0 s) was reported as `solver_error` and stopped the run
  after 81 of 120 goals.
  - Fixed: exit 0 with `UNKNOWN` in the output is a timeout.
  - Only that goal was affected, because any earlier timeout would have stopped the run
    the same way. Its result line and markers were removed, and the pilot was resumed;
    the 80 results before it stand.
  - No filter or limit changed.

### 7b: pilot (120 goals; `eval/pilot/`, report by `Test/eval_pilot.py eval/pilot`)

- **Completion.** 120 of 120 results. 0 `decoder_bug`, 0 harness or solver errors after the
  timeout fix above. Wall time 33.4 min in total (two driver runs).
- **Outcomes.**

  | run | tier | proved | no proof ≤ 10 | crash (oom) | goal rejected | timeout |
  | --- | --- | --- | --- | --- | --- | --- |
  | main | A (50) | 2 | 29 | 13 | 6 | 0 |
  | main | B (50) | 16 | 23 | 7 | 3 | 1 (solver) |
  | R1b | B (20) | 2 | 11 | 7 | 0 | 0 |

  Proofs were found at N = 1 (9), 2 (6), 3 (3), 4 (1), 6 (1). No watchdog crash occurred:
  every crash was the 2.5 GB cap.
- **Baselines** (only for goals whose shard did not crash: 37 of 50 in Tier A, 43 of 50 in
  Tier B).
  - `solve_by_elim`, like-for-like and default alike: Tier A closed 12, heartbeats 12,
    failed 12, max_rec_depth 1; Tier B closed 29, heartbeats 8, failed 6.
  - `exact?`: Tier A `closed_self` 36, `closed_other` 1; Tier B `closed_other` 21, `none`
    17, `closed_self` 5. `apply?`: the same closures, with `partial` in place of `none`.
- **Warm-up.** 23 shard starts (one per crash restart); 589 ms on average (max 612); RSS
  729 → 905 MB.
- **Time.** About 16 s per goal on average, plus 0.8 s overhead per goal. By |H_main|
  bucket: 0–5 about 7–8 s (13 s in R1b with H_full); 6–10 32–44 s; 11–20 30–50 s.
- **Projection of the full run (6,300 goals): 30.6 h.**
  - By run and tier: main A 15.4 h, main B 13.9 h, R1b 1.3 h.
  - By outcome:
    - main A: no proof 8.2 h, oom 4.9 h, rejected 1.8 h, proved 0.6 h;
    - main B: no proof 7.0 h, oom 3.6 h, timeout 1.8 h, rejected 1.4 h, proved 0.1 h;
    - R1b: oom 0.8 h, no proof 0.5 h.
  - This is over the 8 h of §5, so a sample-size reduction is proposed and awaits approval
    (§10.3). Nothing has been tuned on the pilot.
- **Gap found by the pilot (not yet changed).** A shard OOM during the `solve_by_sat` N loop
  also loses that goal's baselines, because they run after it. That is 13 of 50 Tier A
  goals and 7 of 50 Tier B goals in the pilot, so R4 would miss them. Proposed fix: run the
  baselines first. They take milliseconds and start from a fresh state, so the order
  changes no result.

### 7b: full run on the test machine (EVAL_PLAN §10.5)

EVAL_PLAN §10.5 was added on 18 November 2026. It sets out the decisions taken after the
pilot: no sample reduction, baselines first, like-for-like `solve_by_elim` without default
lemmas, a rule for parallel shards, calibration, and a push after each shard.

- **Test machine (recorded 19 November 2026).**
  - CPU: Intel Core i7-10510U @ 1.80 GHz, 4 physical cores (8 threads), 1 socket.
  - RAM: 7,735 MiB (7.55 GiB) in total, about 2.2 GiB already in use before any run
    (mostly a Firefox session, about 1.6 GiB, plus the Claude Code session).
  - Swap: 2 GiB partition (`/dev/nvme0n1p2`). The original machine had none. The
    evaluation slices set `MemorySwapMax=0`, so the cap still bounds resident memory.
  - OS: Arch Linux, kernel 7.3.4-arch1-2; systemd 262 (262.2-1-arch).
  - cgroup v2; the user manager delegates `cpu memory pids`.
  - Disk: 419 GB free on `/`. `/tmp` is a tmpfs (3.8 GiB), so solver inputs stay in
    `OUTDIR/tmp` as before.
- **Parallel shards (§10.5 decision 4).** The rule allows
  P ≤ min(4 − 1, ⌊(7.55 − 2) / 2.6⌋) = min(3, 2) = 2. Counting RAM as 8.11 GB gives the
  same. *Decision (owner):* **P = 1**. With about 2.2 GB already in use, two 2.5 GB shards
  would leave too little headroom. The parallel-mode resume and OOM checks are therefore
  not needed.
- **Environment check failed at first: the build. Fixed by setting `vm.overcommit_memory = 1` (deviation).**
  - After the toolchain was installed, `lake build eval_corpus eval_run` sometimes failed:
    `lake` could not spawn `clang` and `lean` ("resource exhausted (error code: 12, not
    enough memory)"). A clean rebuild reproduced it with 6 failed spawns, with about
    4.4 GiB free, no cgroup limit and `ulimit -v` unlimited.
  - Cause, from the kernel log: `__vm_enough_memory: … comm: lake, bytes: 10737459200 not
    enough memory for the allocation` (also 11811205120). In heuristic mode
    (`vm.overcommit_memory = 0`) the kernel refuses any single commit larger than RAM +
    swap, which is 9.55 GiB here. `lake` holds about 10 to 11 GiB of accounted private
    arenas (1 to 4 GiB each, flag `ac` in `smaps`) for about 128 MB resident. When it
    forks to spawn a child, that whole amount is charged at once and refused. This is
    reserved address space, not memory pressure.
  - The development machine had the same failure: the intermittent `lake` ENOMEM of
    milestone 5 and the solver-spawn ENOMEM of milestone 1. It most likely also explains
    the spawn ENOMEM seen there in 7b testing. The pilot has 0 `memout(N, spawn)`
    outcomes, so no pilot result depends on it.
  - The shard is also a forking process with a large reserved address space, so under
    mode 0 `memout(N, spawn)` would measure a kernel heuristic, not the pre-registered
    2.5 GB cap.
  - *Fix (owner-approved, 19 November 2026):* `vm.overcommit_memory = 1`, made persistent
    in `/etc/sysctl.d/99-solvebysat-eval.conf`. Resident memory is still bounded by the
    cgroup slices, so the cap is unchanged. Two clean rebuilds after the change: 0 ENOMEM,
    0 kernel refusals. No code, filter or limit changed.
- **Environment checks (after the fix), 19 November 2026. All pass.**
  - Build: two clean rebuilds, `lake build` then `lake build eval_corpus eval_run`, give 0
    errors. *Gap in CLAUDE.md's check list:* the named harness also needs
    `lake build Test.EvalNamed`. It is loaded at run time, not linked, so a clean build
    does not produce it, and the first named run stopped with "object file … EvalNamed.olean
    does not exist". CLAUDE.md now lists it.
  - Corpus determinism: the rebuild under the cap (16.1 s, 788 MB peak) is byte-identical
    after the header: `corpus_A` 82c42f9261ad, `corpus_B` e74e5dd25bd8, `corpus_stats`
    a332af976598.
  - `Test/run_all.sh`: exit 0 in 15 min 17 s (log `eval/calib/run_all.log`). M0 902/902;
    M1 19/19 (differentials: 7,500 comparisons with 2,551 provable and 0 mismatches; with
    binders 7,500 / 2,346 / 0; with data 15,000 / 3,854 / 0); M4 unit 4/4; M5 10/10; every
    `#guard_msgs` and expected-error check as before.
  - Named cases through the harness, on the committed (pre-step-3) harness: 36 of 36
    agree with the test suite. Every `min k` is proved at k; F1–F3, G2, G2-nostatic, A3a,
    D2b, D5 and D6 give `no_proof_le_Nmax`; F4 is proved at 5; U1 gives `limitation`.
  - Memory cap: `systemd-run --user --scope -p MemoryMax=300M -p MemorySwapMax=0` kills a
    600 MB allocation (exit 137) and lets a 100 MB one finish.
- **Harness changes (step 3; EVAL_PLAN §10.5 decisions 2–4).** The tactic, encoder,
  decoder, corpus, filters and limits are unchanged.
  - *Baselines first (decision 2).* Per goal, `Test/EvalRun.lean` now runs the three
    baselines, then the `solve_by_sat` N loop.
    - Each baseline, and the N loop after them, is its own `runMeta` call, which rebuilds
      the goal. Each therefore starts from a fresh Core and Meta state.
      *Decision:* this is stricter than `saveState`/`restore`, because in 4.36
      `SavedState.restore` keeps `Meta.Cache` ("`Meta.Cache` is kept, except for the type
      class resolution cache"). Running the baselines first in a shared MetaM could then
      warm caches for the N loop.
    - The shard records `rss_before_baselines_mb`, `rss_after_baselines_mb` and
      `hwm_after_baselines_mb`.
    - The baselines are written to `OUTDIR/baselines.jsonl` as soon as they finish. The
      driver merges that line into the goal's crash record (`oom`, `watchdog`, `signal`,
      or `unknown` on resume). *Found while testing:* without this, the baselines lived
      only in the shard's final result line, so a crash in the N loop still lost them.
      The first version of the change had this gap; the forced-OOM test showed it.
    - Started markers also carry the phase (`{key, phase: baselines|sat}`), and crash
      records get `phase`. A crash during the baselines (`phase: baselines`) loses the
      N loop instead.
    - Baselines no longer depend on the N loop's result. Before, a decoder bug skipped
      them; a decoder bug still stops the run.
  - *Like-for-like `solve_by_elim` (decision 3).* The lemmas are `H_main` alone, with the
    local hypotheses, `symm := false`, `exfalso := false`, `maxDepth := 10`. The default
    configuration still adds `rfl`, `trivial`, `congrFun` and `congrArg`.
    *API check (4.36.0):* `mkAssumptionSet (noDefaults := true)`, which is `only`, also
    drops the local hypotheses (`if noDefaults && !star then pure []`). So it is called
    with `false`, and the four defaults are left out of the lemma list instead.
  - *Header (decision 4).* `header.json` now records `parallel_shards` (1), `machine`
    (CPU, physical cores, threads, RAM, swap, OS, kernel, systemd,
    `vm_overcommit_memory`), `min_free_mb`, the baseline order and the like-for-like
    definition. P = 1, so there is no parallel mode and no parallel-mode checks.
  - *Stop conditions of the full-run instructions, in `Test/eval_driver.py`.*
    - Exit 7: the memory outside the run slice falls below 1,024 MB. This is measured as
      `MemAvailable` minus what the slice may still take (cap − `memory.current`), so it
      counts the slice at its full cap and only falls when the rest of the machine
      grows. At the start it is about 2,860 MB. The shard is killed, the unfinished
      goal's markers are removed so that a rerun runs it again (an external stop, not a
      property of the goal), and the stop goes to `driver.jsonl`.
    - Exit 8: a crash cause other than `oom` or `watchdog` occurs a second time in OUTDIR.
  - *Publishing (decision 6).*
    - `--after-shard CMD` runs `Test/eval_publish.sh` after each completed shard. That
      script writes `STATUS.md` with `Test/eval_status.py`, commits OUTDIR and pushes to
      `eval-m7` (3 tries; a failed push is retried after the next shard).
    - `Test/eval_full.sh` is the detached wrapper. On a stop it appends a short record to
      NOTES.md and pushes; on completion it appends the outcome tables.
    - The status projection uses the pilot's per-stratum mean times until a stratum has 5
      finished goals in the full run, plus the pilot's 0.8 s overhead per goal, and shows
      the observed throughput too.
- **Acceptance after the changes.**
  - *Resume* (`eval/test_runs/resume_test.sh`, 12 Tier A specs, shards of 5): (a) SIGKILL
    to the shard gives `crash(shard, signal 9)` and a restart; (b) SIGKILL to the driver
    kills its shard too ("still alive? no"), and the rerun records `crash(shard, unknown)`.
    12 specs, 12 distinct started keys, 12 result lines, 0 missing, 0 duplicated,
    0 extra. Every crash record has its baselines.
  - *Forced OOM* (`eval/test_runs/oom_test.sh`): at a 1,200 MB cap, `crash(shard, oom)` at
    `last_N` 6, as on the development machine. At the real 2,500 MB cap, `crash(shard, oom)`
    at `last_N` 10. The development machine gave 9, and so did a run here earlier today
    with the first version of the change. So the exact N at which this goal reaches the
    cap varies by one between runs. Both records carry the baselines.
  - *Stops:* forced low-memory threshold before any goal (exit 7, no markers left); during
    a goal, with 1.5 GB allocated outside the slice and the threshold at 2,000 MB
    (headroom 1,346 MB, exit 7, that goal's markers removed, `unfinished_rerun` logged);
    two SIGTERMs to the shard (two `crash(shard, signal 15)`, then exit 8). Outputs are
    under `eval/test_runs/stop_*`.
- **Calibration (§10.5 decision 5), 19 November 2026. Passed; no stop condition.**
  - Test suite: `Test/run_all.sh`, exit 0 (above).
  - Named cases on the changed harness: 36 of 36 identical to the run on the committed
    harness (`eval/calib/named/`).
  - Pilot again: 120 goals with the new baseline order (`eval/calib/pilot/`), 38.0 min
    wall in one driver run. The goal-by-goal comparison with the development machine's
    `eval/pilot/` is `eval/calib/compare.txt`, from `Test/eval_compare.py`.
    - 0 decoder bugs, solver errors or harness errors. **0 different proved N.** The same
      20 goals are proved, at the same N.
    - 117 of 120 `solve_by_sat` outcomes are identical. Three resource differences, all
      at a limit, with identical CNFs at every N:
      - `main:B/List.foldl_push_eq_append/4` (|H| 4): `crash(oom)` at N = 10 on the
        development machine; `no_proof_le_Nmax` here. N = 10 has 9.93 M clauses; the
        solver's peak is 1,324 MB and the shard's high-water mark 1,801 MB, so the slice
        total sits at the 2,500 MB cap and the outcome flips with small changes in
        timing or memory.
      - `main:B/String.Slice.sliceTo_sliceTo/12`: `crash(oom)` with `last_N` 7 there, 8
        here. Same cause; `A/Array.mem_of_mem_erase` in the OOM test moved 9 → 10 the
        same way.
      - `main:B/UInt16.sizeOf/1` (|H| 16): solver timeout at N = 10 there, at N = 9 here.
        Its N = 9 solve took 19.6 s there, under the 20 s limit; this machine is slower
        (N = 8: 9.5 s there, 11.1 s here; median loop time over the 63 goals that are
        `no_proof_le_Nmax` on both is 1.11× there).
    - Goals that hit a time limit: 1 (`UInt16.sizeOf/1`), as in the development pilot.
    - Baselines: now present for all 100 main-run goals (80 in the development pilot,
      where shard OOMs lost 20). `sbe_default` and `library_search` are identical on every
      goal that has them in both runs. `sbe_like` changed on 4 goals, as decision 3
      expects (it lost `rfl`, `trivial`, `congrFun` and `congrArg`): `heartbeats → closed`
      3, `heartbeats → failed` 1. All 26 crashes are in the N loop (`phase: sat`); none
      occurred during the baselines. Shard RSS grows over the baselines by a median of 0
      and at most 79 MB.
    - Outcomes here: main A proved 2, no proof 29, crash(oom) 13, goal rejected 6; main B
      proved 16, no proof 24, crash(oom) 6, goal rejected 3, timeout(solver) 1; R1b
      proved 2, no proof 11, crash(oom) 7.
    - Warm-up: 21 shard starts, 727 ms on average, RSS 741 → 911 MB.
  - Projection for the full run on this machine (`Test/eval_pilot.py eval/calib/pilot`):
    **35.5 h** (main A 19.4 h, main B 14.8 h, R1b 1.4 h), against 30.6 h on the
    development machine.
- **Full run started** 19 November 2026, 10:15, detached (`setsid nohup Test/eval_full.sh`),
  P = 1, results in `eval/full/`.
- **Commit author rewrite (owner-approved, 19 November).** This machine's global git
  config used a private address, so GitHub refused the pushes (GH007, email privacy).
  The repo now sets `user.email` to the noreply address of the earlier history. The 4
  unpushed commits were re-created with that address: same trees, messages and dates,
  built with `commit-tree`/`update-ref` so that the running driver's files were never
  touched. Old → new hashes: 445f29a → 977c867, 1b777b2 → c81e323, 6ef9ea2 → c3a3ec8,
  e9f77e7 → ef0c75b. `eval/full/header.json` records the start commit as `6ef9ea2`, which
  is now `c3a3ec8` (same tree).
- **Full run stopped (recorded automatically by `Test/eval_full.sh`, 2026-11-19 17:00:25).**
  Driver exit 3: Driver ended: STOPPED: decoder bug or solver error (see results.jsonl)..
  Last driver output:
  ```
  crash(shard, oom) on main:A/List.getElem_scanl
  crash(shard, oom) on main:A/List.getLast?_drop
  STOP: "decoder_bug" on main:A/List.getLast_eq_head_reverse: "solve_by_sat: decoder failed on a satisfiable CNF (bug).\nskeleton: fun α#0 l#1 h => Eq.symm(List.head_reverse(fun a0@g5 => h(List.reverse_eq_nil_iff.mp(a0@g5))))\nerror: Tactic `introN` failed: The metavariable below has already been assigned\n\nNote: This likely indicates an internal error in this tactic or a prior one\n\ncase h\nα✝ : Type u_1\nl✝ : List α✝\nh✝ : l✝ = [] → False\n⊢ l✝.reverse = [] → False"
  STOP: shard exited with 3 (decoder bug or solver error; see results.jsonl)
  === driver exit 3 2026-11-19 17:00:25
  ```
  - Goals done: 774 of 6300 - Crashes by cause: oom 233 

### 7b: decoder bug in the full run (`List.getLast_eq_head_reverse`), found and fixed

- **Stop.** The full run stopped at 17:00 on 19 November after 774 of 6,300 goals (all Tier
  A), with `decoder_bug` on `main:A/List.getLast_eq_head_reverse`. At N = 5 (429,047
  variables, 3,120,313 clauses) the CNF was SAT, with skeleton
  `fun α l h => Eq.symm (List.head_reverse (fun a0 => h (List.reverse_eq_nil_iff.mp a0)))`.
  The replay failed: "`introN` failed: The metavariable below has already been
  assigned", on goal `l.reverse = [] → False`.
- **Reproduced with the tactic alone**, outside the harness:
  `solve_by_sat [Eq.symm, List.head_reverse, List.reverse_eq_nil_iff] (nodes := 5)` on
  `type_of% @List.getLast_eq_head_reverse` gives the same error and skeleton (75 s). A
  3-node problem reproduces it in 1.5 s: `lem : ∀ n (h : P n → False), f n h = 0`, with
  hypothesis `hp : P n → False`, on the goal `f n hp = 0`.
- **Cause: the decoder (SPEC §8 replay), not the compiler or the encoder.**
  - `List.head_reverse : (h : l.reverse ≠ []) → l.reverse.head h = l.getLast _` has a
    head that mentions its own premise.
  - A proof inside a term compiles to `⟨proof⟩` (SPEC §4.4). SPEC §2 rejects a premise
    mentioned in a *binder type*, but not one mentioned in the *head*. So the clause is
    in the class, and the encoding is right: `⟨proof⟩` in the head matches `⟨proof⟩` in
    the target.
  - The replay opens the premise as a natural metavariable `?h`. Unifying the head with
    the target (`… head ?h =?= … head (_proof_1 h✝)`) then *assigns* `?h` to the target's
    proof. Replaying the child on `?h` afterwards breaks SPEC §8's assumption that each
    premise is filled by its child.
  - When the premise has binders, `introN` refuses the assigned metavariable: this bug.
    When it has none, `introN 0` does not check, and the child's `assign` silently
    overwrote the earlier assignment. That gave a correct term by proof irrelevance,
    which is why no earlier test caught it.
  - The compiler's `⟨proof⟩` erasure and the encoder are unchanged and correct. Only the
    decoder is at fault: it relied on an invariant (premise metavariables are unassigned
    until their child is replayed) that the class does not guarantee.
- **Fix (`SolveBySat/Decode.lean`, `instantiateClause`).** Premise metavariables, both
  binder premises and the `Iff.mp`/`Iff.mpr` premise, are created as synthetic opaque.
  - Head unification can then no longer assign them. It compares a premise with the
    target's proof by proof irrelevance, which still unifies their *types*, so clause
    variables determined through the premise are still determined.
  - Only the child fills the premise. `MVarId.assign`, used by the replay, and `introN`
    both work on synthetic opaque metavariables.
  - Built-in rules (`And.intro` and the others) are unaffected: their premises never
    occur in a head.
  - Deviation from the SPEC §8 text: "open its binders as metavariables" now reads
    "… premises as synthetic opaque metavariables".
- **Regression tests: `Test/M7Lean.lean`, added to `Test/run_all.sh` and the
  `LeanTests` lib.** Each success has its minimality check.
  - R1a: a premise with a binder, 3 nodes, with the printed term
    `fun P f lem n hp => lem n fun a => hp a`.
  - R1b: the same with `¬`.
  - R1c: a premise without binders, 2 nodes.
  - R1d: a premise without binders, where the target holds a different proof (`q r`)
    from the child's (`hq`). The term `lem n hq` is accepted by the kernel by proof
    irrelevance.
  - R1e: the full-run goal itself, at 5 nodes, with no proof at 4 (about 2 min).
  - With the fix reverted, R1a, R1b and R1e fail with "decoder failed on a satisfiable
    CNF". R1c and R1d pass either way: they guard the silent-overwrite path.
- **Regression (after the fix):** `Test/run_all.sh` exit 0 in 17 min 21 s
  (`eval/calib/run_all_fix.log`). M0 902/902; M1 19/19 (differentials 7,500 / 2,551 / 0
  mismatches; with binders 7,500 / 2,346 / 0); M4 unit 4/4; M5 10/10 (with data
  15,000 / 3,854 / 0); `Test/M2.lean`, `M3.lean`, `M4Lean.lean`, `M5Lean.lean` and the
  new `M7Lean.lean` all pass. Named cases through the harness: 36 of 36 identical to
  before the fix (outcome, N and skeleton; `eval/fix_check/named/`).
- **Effect on results so far.** The changed code runs only after a SAT answer, and the N
  loop stops at its first SAT. So the only results it can affect are the goals that
  reached SAT. The CNFs, solver calls, crashes, timeouts, rejections and baselines are
  untouched. Check (`eval/fix_check/`, `compare.txt`): the 64 full-run goals that
  reached SAT (63 `proved` plus the bug) and the 20 proved goals of the calibration pilot
  were rerun with the fix. That is 83 distinct goals; `A/Int16.le_of_lt` is in both sets.
  - 82 of 83 are identical in outcome, N and skeleton.
  - The bug goal is now `proved` at N = 5.
  - No goal changes N or skeleton.
  - The 773 other results of `eval/full/` and the calibration therefore stand as
    computed.
- **Not yet resumed: waiting for the owner.** Proposal: remove the `decoder_bug` line and
  that goal's markers from `eval/full/`, as was done in the pilot for the `solver_error`
  goal, so that the resumed run recomputes it with the fix. Then resume
  `Test/eval_full.sh`, recording the fix commit as the commit of the resumed part.
- **Resumed (owner-approved, 19 November 2026).** The `decoder_bug` result line of
  `main:A/List.getLast_eq_head_reverse`, its 8 started and progress markers and its
  baselines line were removed from `eval/full/`. The removed lines stay in git history at
  `ef9805f`. `results.jsonl` went from 774 to 773 lines. The run resumed with the same
  wrapper (`Test/eval_full.sh`) on commit `2394acf`, which has the decoder fix.
  `eval/full/header.json` is kept as written at the start: commit `6ef9ea2`, now
  `c3a3ec8`. Results written after the resume come from the fixed decoder; per the check
  above, that differs from the start commit only on goals whose CNF is SAT, and there
  only in being able to decode the case of this bug. No filter, seed or limit changed.
  - In the resumed run, `main:A/List.getLast_eq_head_reverse` is `proved` at N = 5, with
    the skeleton the failed decode had reported.
  - On resume, the driver numbers the remaining goals' shards from `shard_0000.jsonl`
    again, overwriting the first part's shard spec lists. These are input lists only, and
    the originals are in git history at `342d184`. Shard counts in `STATUS.md` are
    computed from the full spec order, not from these files.
- **Full run stopped (recorded automatically by `Test/eval_full.sh`, 2026-11-20 15:38:38).**
  Driver exit 3: Driver ended: STOPPED: decoder bug or solver error (see results.jsonl)..
  Last driver output:
  ```
  crash(shard, oom) on main:B/Nat.pos_of_lt_mul_left/1
  crash(shard, oom) on main:B/Nat.pos_of_lt_mul_left/2
  STOP: "decoder_bug" on main:B/Nat.pred_eq_self_iff/22: "solve_by_sat: decoder failed on a satisfiable CNF (bug).\nskeleton: fun n#0 n#1 x_0#2 x_0#3 h2@g0 a5@g0 => Ne.symm(fun a0@g2 => Nat.succ_ne_self(a0@g2), a5@g0)\nerror: node 3: the head ?a = ?b of a0@g2 does not unify with the target Nat.succ ?n = ?n"
  STOP: shard exited with 3 (decoder bug or solver error; see results.jsonl)
  === driver exit 3 2026-11-20 15:38:37
  ```
  - Goals done: 4246 of 6300 - Crashes by cause: oom 1010 

### 7b: second decoder bug in the full run (`Nat.pred_eq_self_iff`), found and fixed

- **The goal.** `main:B/Nat.pred_eq_self_iff/22`, Tier B, with H = {`Ne.symm`,
  `Nat.succ_ne_self`}:
  `∀ {n : Nat} (n_1 : Nat), n = n_1 + 1 → ∀ (x_0 x_0 : Nat), x_0 ≠ x_0.succ`.
  N = 1–3 are UNSAT and N = 4 is SAT. The model's proof is
  `Ne.symm (fun a0 => Nat.succ_ne_self _ a0) a5`, and the decode failed at node 3: "the head
  ?a = ?b of a0@g2 does not unify with the target Nat.succ ?n = ?n".
- **Cause: the decoder used its caller's unifier configuration.**
  - Node 3 uses the hypothesis `a0 : ?a = ?b`. Node 2 introduced it while opening `Ne.symm`'s
    premise `?a ≠ ?b`. `?a` and `?b` were created at node 1, outside `a0`.
  - `?n` was created at node 2, inside `a0`. Unifying the two equations assigns
    `?a := Nat.succ ?n`. That needs `?n` restricted to `?a`'s smaller local context, which
    Lean's `checkAssignment` does only under `ctxApprox`.
  - The elaborator runs tactics with `foApprox` and `ctxApprox` on (checked with `run_tac`
    in 4.36: `ctxApprox true`, `foApprox true`, `quasiPatternApprox false`). So the tactic
    proves this goal. Run as `solve_by_sat [Nat.succ_ne_self, Ne.symm] (nodes := 4)`, it
    gives the same skeleton.
  - The harness's `runMeta` is a bare `MetaM` with every approximation off. The same CNF
    and the same model fail there. Reproduced outside the harness by running `decode` under
    a fresh `Core.Context`.
  - The restriction is sound here. `?n`'s value (`x_0`) is outside `a0`, as the encoder's
    scope clauses (SPEC §6.7) guarantee for every grounding. A model whose value used `a0`
    would be UNSAT, not a decode.
- **Fix (`SolveBySat/Decode.lean`, `decode`).** The whole decode runs under
  `withConfig (fun c => { c with foApprox := true, ctxApprox := true })`, the tactic's
  configuration, whatever the caller's.
  - This does not change the tactic, which already ran with these settings.
  - It changes the harness, and the M1/M4/M5 test executables, which call `decode` from
    a bare `MetaM`. They now decode as the tactic does.
  - The compiler is unaffected: it never assigns metavariables (only `inferType` and
    `isProp`, no `isDefEq`). So CNFs, rejections and baselines are unaffected.
  - Not in SPEC §8, which does not name a unifier configuration. It is recorded here as a
    clarification, not a change of the class.
- **Regression tests: `Test/M7Lean.lean`, R2.** They run `solveCore` under `withConfig`
  with every approximation off. Each success has its minimality check.
  - R2a: `∀ x : Nat, x ≠ x.succ` from the same two lemmas, 4 nodes, with the printed term
    `fun x a => Ne.symm (fun a => Nat.succ_ne_self x a) a`. No proof at 3 nodes.
  - R2b: the full run's goal, 4 nodes, and none at 3.
  - With the fix reverted, R2a and R2b fail with "decoder failed on a satisfiable CNF".
- **Regression (after the fix):** `Test/run_all.sh` exit 0 in 17 min 15 s
  (`eval/fix_check2/run_all.log`).
  - Test executables: M0 902/902; M1 19/19 (differentials 7,500 / 2,551 / 0 mismatches;
    with binders 7,500 / 2,346 / 0); M4 unit 4/4; M5 10/10 (with data 15,000 / 3,854 / 0).
  - Lean test files: `Test/M2.lean`, `M3.lean`, `M4Lean.lean`, `M5Lean.lean` and
    `M7Lean.lean` (R1 and R2) all pass.
  - Named cases through the harness: 36 of 36 identical to before the fix in outcome, N
    and skeleton, including the documented `limitation` case
    (`eval/fix_check2/compare.txt`).
- **Effect on results so far.** As with the first fix, the change runs only after a SAT
  answer, so only goals that reached SAT can be affected. No result so far is a
  `limitation`. The check reran with the fix every full-run goal that reached SAT (492
  `proved` plus the bug) and the 20 proved goals of the calibration pilot: 501 distinct
  goals, without baselines (`eval/fix_check2/sat/`).
  - 500 of 501 are identical in outcome, N and skeleton.
  - The bug goal is now `proved` at N = 4, with the skeleton the failed decode had
    reported.
  - The other 3,753 results of `eval/full/`, and the calibration, stand as computed.
- **Resume (owner-approved, 20 November 2026), as after the first fix.**
  - The `decoder_bug` result line of `main:B/Nat.pred_eq_self_iff/22` is removed from
    `eval/full/`, together with its 7 started and progress markers and its baselines
    line. The removed lines stay in git history at `01a9430`.
  - Then `Test/eval_full.sh` is resumed on the commit with this fix.
  - `eval/full/header.json` stays as written at the start.
- **Full run finished (recorded automatically by `Test/eval_full.sh`, 2026-11-21 04:30:24).** The tables were checked against `eval/full/results.jsonl` in the final record below.

  | run | tier | goals | crash(oom) | goal_rejected | no_proof_le_Nmax | proved | timeout(solver) |
  | --- | --- | --- | --- | --- | --- | --- | --- |
  | main | A | 3000 | 819 | 272 | 1711 | 140 | 58 |
  | main | B | 3000 | 496 | 297 | 1363 | 828 | 16 |
  | r1b | B | 300 | 60 | 28 | 121 | 87 | 4 |
  
  Proved at N: 1: 598, 2: 212, 3: 123, 4: 52, 5: 35, 6: 12, 7: 12, 8: 7, 9: 4
  
  - Tier A (3000 goals with baselines):
    - sbe_like: failed 1137, closed 977, heartbeats 875, max_rec_depth 11
    - sbe_default: failed 1076, heartbeats 971, closed 943, max_rec_depth 10
    - exact: closed_self 2655, none 182, closed_other 159, heartbeats 2, max_rec_depth 2
    - apply: closed_self 2655, partial 182, closed_other 159, heartbeats 2, max_rec_depth 2
  - Tier B (3000 goals with baselines):
    - sbe_like: closed 2069, failed 476, heartbeats 447, max_rec_depth 8
    - sbe_default: closed 1987, heartbeats 642, failed 363, max_rec_depth 8
    - exact: closed_other 1371, none 1285, closed_self 327, max_rec_depth 9, heartbeats 8
    - apply: closed_other 1371, partial 1285, closed_self 327, max_rec_depth 9, heartbeats 8

### 7b: full run, final record (`eval/full/`)

- **Completeness.** `results.jsonl` has 6,300 lines for the 6,300 specs of
  `eval/specs_full.jsonl`, with no key missing, duplicated or extra.
  - All 6,000 `main` goals have their baselines, including the 1,375 that crashed: the
    baselines run before the N loop (decision 2).
  - The `r1b` run has no baselines, by design.
  - In the final results: no `decoder_bug`, `solver_error`, `harness_error`, `memout` or
    `limitation`.
- **Outcomes (solve_by_sat) per run and tier:**

  | run | tier | goals | proved | no_proof_le_Nmax | crash (oom) | goal_rejected | timeout (solver) |
  | --- | --- | --- | --- | --- | --- | --- | --- |
  | main | A | 3,000 | 140 | 1,711 | 819 | 272 | 58 |
  | main | B | 3,000 | 828 | 1,363 | 496 | 297 | 16 |
  | r1b | B | 300 | 87 | 121 | 60 | 28 | 4 |

- **Proved at N:**

  | run | tier | N = 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
  | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
  | main | A | 18 | 25 | 37 | 19 | 21 | 6 | 8 | 4 | 2 |
  | main | B | 528 | 167 | 78 | 28 | 13 | 6 | 4 | 3 | 1 |
  | r1b | B | 52 | 20 | 8 | 5 | 1 | 0 | 0 | 0 | 1 |

  No proof at N = 10.
- **Crashes.**
  - All 1,375 have cause `oom` and occurred in the SAT phase, none during the baselines.
  - The last N reached, from 1 to 10: 14, 46, 100, 127, 173, 177, 165, 186, 195, 192.
  - No other crash cause occurred, so the repeated-cause stop never applied. Free memory
    outside the eval slices never fell below the 1 GB stop threshold.
- **Time limits.** 78 goals hit a time limit, all at the solver's per-call limit: 58 in
  `main` A, 16 in `main` B and 4 in `r1b`. No loop timeouts and no watchdog kills.
- **Baselines (`main`, 3,000 goals per tier):**

  | tier | baseline | outcomes |
  | --- | --- | --- |
  | A | sbe_like | failed 1,137, closed 977, heartbeats 875, max_rec_depth 11 |
  | A | sbe_default | failed 1,076, heartbeats 971, closed 943, max_rec_depth 10 |
  | A | exact? | closed_self 2,655, none 182, closed_other 159, heartbeats 2, max_rec_depth 2 |
  | A | apply? | closed_self 2,655, partial 182, closed_other 159, heartbeats 2, max_rec_depth 2 |
  | B | sbe_like | closed 2,069, failed 476, heartbeats 447, max_rec_depth 8 |
  | B | sbe_default | closed 1,987, heartbeats 642, failed 363, max_rec_depth 8 |
  | B | exact? | closed_other 1,371, none 1,285, closed_self 327, max_rec_depth 9, heartbeats 8 |
  | B | apply? | closed_other 1,371, partial 1,285, closed_self 327, max_rec_depth 9, heartbeats 8 |

  Overlap with `solve_by_sat`'s proved goals, counted only and not analysed (that is 7d):

  | tier | solve_by_sat proved | sbe_like closed | both | solve_by_sat only | sbe_like only | sbe_default closed | both | solve_by_sat only |
  | --- | --- | --- | --- | --- | --- | --- | --- | --- |
  | A | 140 | 977 | 82 | 58 | 895 | 943 | 75 | 65 |
  | B | 828 | 2,069 | 797 | 31 | 1,272 | 1,987 | 796 | 32 |

- **Wall time.** Three driver runs (`eval/full/driver.log`) total 37 h 27 min (37.46 h),
  against this machine's calibrated projection of 35.5 h.

  | start | end | duration | ended by |
  | --- | --- | --- | --- |
  | 19 Nov 10:15:33 | 19 Nov 17:00:25 | 6 h 45 min | first decoder bug |
  | 19 Nov 18:08:48 | 20 Nov 15:38:37 | 21 h 30 min | second decoder bug |
  | 20 Nov 19:17:34 | 21 Nov 04:30:23 | 9 h 13 min | finished |

  Elapsed from first start to finish: 42 h 15 min, including the two stops for the fixes.
- **Code versions.**
  - Results written before 19 Nov 17:00 come from the start commit (`6ef9ea2`, rewritten
    as `c3a3ec8`).
  - Results written from 18:08 that day to 20 Nov 15:38 come from `2394acf` (first fix).
  - The rest come from `f35c182` (second fix).
  - Both fixes change only the decoder. The reruns in `eval/fix_check/` and
    `eval/fix_check2/` show that all earlier results are identical under the fixed
    decoder, except the two bug goals, which were recomputed.
  - No filter, seed, sample size or limit changed during the run.
- **Not done, as instructed:** 7c (typed scaling) and `EVAL.md` (7d).
- **Regression:** `Test/run_all.sh` exit 0 on the final code (`01a9430`, unchanged
  since; `eval/fix_check2/run_all.log`): M0 902/902, M1 19/19, M4 4/4, M5 10/10, and the
  Lean test files M2, M3, M4Lean, M5Lean and M7Lean (R1, R2) all pass. Named harness
  cases 36/36 unchanged. The full run ends with 0 decoder bugs, solver errors or harness
  errors.

### 7d-1: rule 4 of §3.3 (numerals) made exact (EVAL_PLAN §10.6)

Fixed and written here before any numeral flag or any R2 count was computed. R2 is reported
both with and without rule 4.

- **Where it is computed.** A new corpus annotation, `eval/corpus_numerals.jsonl` (one line per
  Tier A and Tier B goal id), produced by `Test/EvalNumerals.lean` (`lake exe eval_numerals`)
  from the corpus and the imported environment alone. The tactic is not run; the compiler is
  used read-only for its `preprocess`. `eval/report.py` reads the file as part of the corpus.
- **The rule.** Let p be the goal's oracle term: Tier A, the theorem's proof value; Tier B, the
  closed oracle subterm `fun ctx => e`, rebuilt by the 7a walker from (theorem, position).
  1. Walk p in the 7a walker's traversal: λ-bodies with binders entered as local declarations,
     `let` by zeta, application heads and arguments, `mdata`, `proj`. Binder types are not
     walked. The budget is the 7a walk budget, 20,000 visited nodes.
  2. **Checked positions.** (a) The root: T = `inferType p` against A = the goal's closed type.
     (b) Every argument aᵢ of every application `f a₁ … aₙ` in p for which aᵢ is a proof:
     T = `inferType aᵢ` against A = the binder type of `f a₁ … aᵢ₋₁`'s type
     (`instantiateForall` after `whnf` where needed; a position whose expected type cannot be
     computed is skipped and counted).
  3. Both A and T go through the compiler's `preprocess` (instantiate, zeta, `mdata` removed,
     `Not`/`Ne`/`GE.ge`/`GT.gt` unfolded, β, levels normalised).
  4. **Syntactic equality** is SPEC 2.2's: structural equality with bound variables by
     position, universe levels compared after normalisation, and any two proofs equal (proof
     irrelevance: a pair of subterms that are both proofs is equal).
  5. **Mismatch and its position.** If A and T are not equal, the mismatch position is the
     first differing pair in a simultaneous pre-order traversal: two subterms whose kinds,
     head constants, levels, literals, bound-variable indices or argument counts differ.
  6. **Numeral mismatch.** The mismatch is a *numeral mismatch* if, on either side, the
     differing subterm or any subterm enclosing it on the path from the root of A or T is a
     *numeral*: an application of `OfNat.ofNat` (any type, any arguments) or a raw
     natural-number literal (`Expr.lit (.natVal _)`).
  7. **Rule 4 holds** for the goal iff at least one checked position in p has a numeral
     mismatch. If the walk is cut at the budget, the rule is decided on the part walked, and
     the cut is recorded (`cut`).
- **Also recorded, for the reviews only (not a §3.3 rule):** `mismatch_any`, whether any checked
  position has a mismatch of any kind, with the first one printed (A side, T side, outermost
  differing pair), and the number of checked and skipped positions.
- **Reasons for each choice.**
  - *Mismatches, not occurrences.* The rule says "in a position that matching would need to
    see through". A numeral that appears identically on both sides is matched syntactically
    (D7: `∃ n : Nat, n = 1` is proved), so counting every `OfNat.ofNat` would blame goals that
    numerals do not block. Matching has to see through a position exactly where the kernel
    accepts the oracle term only by definitional unfolding, which is where the expected and
    inferred types differ after the compiler's preprocessing.
  - *Proof arguments and the root only.* `solve_by_sat` matches propositions: a clause's head
    against a target, a premise against a child's target. Data arguments are not matched;
    clause variables are determined by unification. The oracle term's proof arguments and its
    root are the places where an oracle step's conclusion meets what is expected of it. A
    `show`/type ascription in the proof appears as `@id T h` and is covered, because `h` is a
    proof argument of `id`.
  - *The compiler's preprocessing and SPEC 2.2's equality.* These are exactly what the tactic
    sees, so a mismatch here is one the tactic cannot get past. A difference that preprocessing
    removes (`Ne`, `GT.gt`, `mdata`, level order) is not a mismatch.
  - *A numeral on the path to the outermost difference.* This is the numeral being looked
    through: D6's `Nat.succ ?n` against `1` differs at the numeral itself, and a different
    instance or literal inside `OfNat.ofNat T n inst` differs below the numeral. A mismatch
    such as `n + 1` against `Nat.succ n` has the numeral `1` inside one side but not on the
    path; it is the unfolding of `HAdd.hAdd` (SPEC 2.4, "unfolding and computation"), not a
    numeral against a constructor, so it is left to rule 6 and the hand review.
  - *`OfNat.ofNat` and raw literals only.* The plan names `OfNat.ofNat`; raw `Nat` literals are
    what it unfolds to (`instOfNatNat n` is a raw literal), so a difference there is the same
    numeral question. Other literal kinds (strings) and `Int.ofNat`/`Nat.cast` coercions are
    not numerals in this sense; they fall to rule 6 and the review.
  - *The 7a walker and budget.* The same traversal defines Tier B goals and the node estimate,
    so the three notions see the same oracle term; the budget is the pre-registered one.

### 7d-1: annotations, report and review samples (fixed before any review)

- **Annotations** (`lake exe eval_numerals`, `Test/EvalNumerals.lean`, under the 2.5 GB cap):
  - `eval/corpus_numerals.jsonl`: rule 4 as fixed above, for all 6,000 corpus goals (46 s,
    774 MB). 0 errors; 162,687 positions checked, 0 skipped; 36 walks cut at the budget.
    Rule 4 holds for 180 Tier A and 105 Tier B goals.
  - `eval/corpus_hcompile.jsonl`: the compiler's verdict on each goal, and on each `H_main`
    constant on its own (`H_full` for the 300 R1b goals) (23 s, 770 MB).
    *Decision:* the 1,375 memory-crash records do not include `H_accepted`/`H_rejected`, since
    the shard died before writing its result line. Rules 1 and 2 of §3.3 and the R1 funnel need
    them. So they are recomputed with `compile goal [c]`, the harness's own call. That is
    compilation only, with no encoding or solving, so it is not a new run. `eval/report.py`
    checks the recomputation against every result that records acceptance: **4,925 agree,
    0 disagree.**
- **Report.** `eval/report.py` writes `EVAL.md` from `eval/full/`, the corpus files (with the
  two annotations) and `eval/reviews/`. It has no charts, because matplotlib is not installed.
- **Review samples (seeded, written by `python3 eval/report.py samples` to
  `eval/reviews/*.sample.txt`).**

  | review | population | reviewed | seed |
  | --- | --- | --- | --- |
  | §3.3 unexplained (main run, rule 6 with rule 4 applied) | 770 | 50 | 70101 |
  | §3.4 / R7: oracle-in-class Tier B goals with `no_proof_le_Nmax` | 158 | 100 | 70102 |
  | E1: like-for-like `solve_by_elim` closed, `solve_by_sat` `no_proof_le_Nmax` | 1,588 | 50 | 70103 |
  | `solve_by_sat` proved, like-for-like `solve_by_elim` did not | 89 (58 A, 31 B) | 89 | – |

  *Deviation (as the 7d-1 instructions provide):* R7 has 158 cases, more than 100, so a seeded
  sample of 100 is reviewed instead of all of them.
  - Oracle-in-class (§3.4) is read as: the goal is accepted, every `H_main` constant is
    accepted, the oracle term has no elimination constant (with §10.4's additions), and the
    node estimate is at most 10.
  - The unexplained and E1 samples pool both tiers.
- **Review tool.** `eval_numerals inspect sbe|nosbe KEY…` rebuilds one goal from the corpus.
  It prints the goal, the oracle term and up to 6 positions where the oracle term's types match
  only definitionally (rule 4's check, with each position reported). With `sbe`, it reruns
  like-for-like `solve_by_elim` as the harness defines it, and applies the same check to that
  proof term. It changes nothing in the tactic, encoder, decoder or compiler. It runs one goal
  at a time, at a reviewer's request; it is not a batch run.

### 7d-1 STOPPED: probable completeness bug (type templates are not preprocessed)

The reviews stopped under rule 4 of the 7d-1 instructions. Nothing has been fixed, nothing rerun.

- **Found by** the E1 review (`main:B/Std.Internal.List.Const.map_insertEntry_perm_filter_map/15`).
  - Like-for-like `solve_by_elim` proves the goal with the 2-node term
    `Decidable.decide.congr_simp _ _ (Bool.not_eq_true _)`. Both constants are in `H_main` and
    the compiler accepts both.
  - `solve_by_sat` reports no proof up to N = 10. `eval_numerals diag` gives UNSAT typed and
    with the static filter off, and **SAT at N = 2 with type templates forgotten**.
- **Cause, in `SolveBySat/Compile.lean` (`recordNode`).** Every type template is
  `compileType (← inferType e)`, built from the raw inferred type. The terms themselves are
  built from preprocessed expressions (SPEC 4.1: `Not`/`Ne`/`GE.ge`/`GT.gt` unfolded, β, levels
  through `Level.normalize`, which "pushes `succ` inside `max`"). SPEC 4.1 says *each type* is
  normalised.
  - Here the target position `instDecidableNot (…)` gets the template `Decidable (Not …)`. The
    clause variable `self : Decidable ?p` gets `?p := (… → False)` from the preprocessed
    target. The syntactic typing clause (SPEC 2.2, §6.8) then excludes the only proof.
- **Minimal reproductions with the tactic** (`eval/reviews/typetemplate_repro.lean`):
  1. `example (b : Bool) : decide (¬ b = true) = decide (b = false) := by
     solve_by_sat [Decidable.decide.congr_simp, Bool.not_eq_true] (nodes := 4)` fails with
     "no proof with at most 4 nodes". With `solve_by_sat.forgetTypes` it finds the 2-node
     proof, which decodes and kernel-checks. The term
     `Decidable.decide.congr_simp _ _ (Bool.not_eq_true b)` checks in Lean.
  2. `example {α : Type u} {β : Type v} (x : List (α × β)) : x = x := by solve_by_sat [Eq.refl]
     (nodes := 3)` fails with "no proof with at most 3 nodes". With a single universe
     (`x : List α`) it is proved in 1 node. The target's `Eq` level is normalised to
     `max (u+1) (v+1)`; `Eq.refl`'s `α : Sort ?u` gets the value `List (α × β)`, whose inferred
     type template is the unnormalised `Sort (succ (max u v))`.
- **Why it is a completeness bug and not a documented limitation.** These proofs are in the
  class as SPEC defines it: syntactic matching and typing on *preprocessed* types. They are
  within N ≤ 10, `solve_by_sat` reports no proof, and no limit explains it. The decoder and
  the encoder are not involved; the compiler builds inconsistent templates. Soundness is not
  affected: the typing clause can only exclude models, and every proof is kernel-checked.
- **Reclassified in the R7 review:** 3 of the 100 sampled cases that I had first put under
  "universe levels (SPEC 2.4)" are this bug: their mismatch is `Sort (succ (max …))` against
  `Sort (max (succ …) (succ …))`. They are now marked `probable_bug` in
  `eval/reviews/r7_soft_completeness.jsonl`:
  - `B/Std.DHashMap.Internal.Raw.Const.toArray_eq_toArray_map_toListModel/7`
  - `B/Std.DHashMap.Internal.Raw₀.Const.get!_emptyWithCapacity/31`
  - `B/Std.DTreeMap.Internal.Impl.Const.toArray_map/18`

  The other level cases (`max ?u ?v` against `u` with `v = 0`, before instantiation) are not
  this bug and stay as SPEC 2.4.
- **Reach (analysis only, no SAT run; `eval_numerals tmplscan`, `eval/tmplscan_7d1.jsonl`, 41 s).**
  For each goal, the scan visits every subterm of the preprocessed goal and of each accepted
  `H_main` constant, and checks whether preprocessing changes the inferred type
  (metadata-only differences ignored). This over-approximates the positions the compiler
  records, so the counts are an upper bound on the goals whose result can change.
  - Main run, Tier A: 882 goals flagged (levels 875, β 3, unfolding 4).
  - Main run, Tier B: 661 goals flagged (all levels).
  - By recorded outcome (Tier A / Tier B): no proof ≤ 10 404 / 256; memory crash 329 / 192;
    goal rejected 139 / 112; solver timeout 3 / 0; proved 7 / 101.
  - A rejected goal cannot change, since the goal is compiled before any typing. A proved goal
    can only get a smaller N. So the results that can change are among the no-proof, crash and
    timeout goals: at most 660 / 521 / 3 (1,184 goals).
- **Review state at the stop.**
  - R7: all 100 reviewed (`eval/reviews/r7_soft_completeness.jsonl`); 3 probable bug as
    above, the rest explained.
  - §3.3 unexplained: all 50 reviewed (`eval/reviews/r2_unexplained.jsonl`). None was marked
    as this bug: the cases that the compiler blocks are classified by the oracle term's first
    definitional mismatch. Classes and counts may move after a fix.
  - E1: 50 `solve_by_elim` proofs rerun (`eval/reviews/e1_sbe_wins.evidence.jsonl`). Of the
    15 that are syntactic, 11 use a constant our compiler rejects (`propext`, `congrArg`,
    `congrFun'`, `ite_congr`, …), 3 are known SPEC 2.4 typing cases, and 1 is this bug. The
    35 with a definitional position are not yet classified.
  - `solve_by_sat`-only (89 goals): not started.
  - EVAL.md: generated, but not final.
- **Decision needed from the owner:** whether and how to fix (the template would be built from
  `preprocess (← inferType e)`), and how to rerun. Candidates: the 1,184 flagged no-proof,
  crash and timeout goals (and the 108 flagged proved goals, whose N can only drop), or all
  non-proved goals.

### 10.7: type-template fix, forest comparison and rerun set (development machine)

EVAL_PLAN §10.7 was added on 21 November 2026; it carries the owner's decisions on the bug
above.

- **Forests before the fix** (step 1). `eval_numerals forests eval/specs_full.jsonl` compiles each
  of the 6,300 specs exactly as the harness does:
  - goal reconstruction as in `goalOf`;
  - `compile goal []`, then `compile goal [c]` for each H constant, then `compile goal accepted`,
    in a `MetaM` with unlimited heartbeats;
  - `H_main`, or `H_full` for R1b.

  The forest is serialised with its derived `Repr` (`goals`, `clauses`, `varTypes`,
  `groundTypes`, `levelVars`, every field the encoder reads), with the status and the accepted
  and rejected constants.
  - Two runs: byte-identical (md5 2eb4951a6b61, 124 MB; committed gzipped as
    `eval/forests/before.jsonl.gz`, 5.2 MB).
  - 5,703 `ok`, 597 `goal_rejected` (= 272 + 297 + 28 in the full run).
  - The accepted constants equal `H_accepted` on all 4,328 result lines that record it; the
    goal rejections agree on all 6,300.
- **Fix (decision 1), `SolveBySat/Compile.lean`.** `recordNode` builds both kinds of template
  (ground terms and non-ground positions) from `preprocess (← inferType e)` instead of the raw
  inferred type.
- **Audit (decision 1).** Every type template is made by `compileType`. Its five call sites:

  | site | type | preprocessed? |
  | --- | --- | --- |
  | `recordNode`, ground terms | `inferType e` | no (**the bug**; fixed) |
  | `recordNode`, positions | `inferType e` | no (**the bug**; fixed) |
  | `classifyBinders` | a binder type of the preprocessed statement | yes |
  | `compileDataClause` (`rootTy`) | the body of the preprocessed statement | yes |
  | `Exists.intro` built-in | the domain α of the preprocessed target | yes |

  The other inferred types in the compiler (`isProp`, `isProof`, `resultType`, `dataEligible`,
  `checkBinderType`) are tested, never compiled into a template.
- **Invariant check (decision 2).** New testing option `solve_by_sat.checkTemplates` (default
  off, so behaviour is unchanged). When it is on, `compileType` throws an internal error if its
  type is changed by `preprocess` (metadata ignored). `eval_numerals checktemplates` compiles
  every corpus goal alone, with each `H_full` constant alone (a superset of `H_main`), and with
  all accepted ones together, with the option on. It counts only errors from the check, so a
  failure cannot pass for an ordinary rejection.
  - With the fix: **6,000 goals, 70,630 (goal, constant) pairs, 0 failures** (248 s).
  - With the fix reverted (mutation): 1,036 goals with a failure. Examples:
    `Decidable ((fun xs => xs = #[] → False) xs) ⇒ Decidable (xs = #[] → False)` (β) and
    `Type (max u_1 u_2)` (levels; the two print alike).
- **Regression tests (decision 3), `Test/M7Lean.lean`, R3.**
  - R3a: `decide (¬ b = true) = decide (b = false)` with
    `[Decidable.decide.congr_simp, Bool.not_eq_true]`, 2 nodes, printed term
    `fun b => Decidable.decide.congr_simp (b = true → False) (b = false) (Bool.not_eq_true b)`;
    no proof at 1 node.
  - R3b: `x = x` for `x : List (α × β)` with `[Eq.refl]`, 1 node, `fun {α} {β} x => Eq.refl x`;
    no proof at 0 nodes.
  - Mutation, with only the fix reverted: R3a fails with "no proof with at most 2 nodes" and
    R3b with "no proof with at most 1 nodes". Both `#print` guards fail. The fix was then
    restored from a copy (`compileType (← preprocess (← inferType e))` at both sites).
- **Forests after the fix** (step 4). Same tool, two runs byte-identical (md5 13ae01664c0a).
  - **1,028 of 6,300 forests changed.** In every case only the forest text changed; no status
    and no accepted-constant list changed.

    | run | tier | changed | proved | no proof ≤ 10 | memory crash | timeout | goal rejected |
    | --- | --- | --- | --- | --- | --- | --- | --- |
    | main | A | 585 of 3,000 | 7 | 297 | 278 | 3 | 0 |
    | main | B | 401 of 3,000 | 59 | 184 | 158 | 0 | 0 |
    | r1b | B | 42 of 300 | 4 | 15 | 23 | 0 | 0 |

    (Columns after "changed" are the original outcomes of the changed goals.)
  - **Against the `tmplscan` upper bound** (main run): 1,543 goals flagged, 986 changed, and
    no changed goal outside the flagged set (flagged and changed 986; flagged, unchanged 557;
    not flagged, unchanged 4,457; not flagged, changed 0). The scan over-approximates, as
    intended: it looks at every subterm, the compiler only at the term positions it records.
- **Rerun set (decisions 4 and 5): `eval/specs_rerun.jsonl`, 1,128 specs.** They are in the order
  of `eval/specs_full.jsonl`, each with `baselines: false` and `rerun_set`:
  - `changed`: the 1,028 goals above (main A 585, main B 401, R1b 42);
  - `spot`: 100 goals whose forest did not change, `random.Random(70201).sample` of the sorted
    keys of the 4,675 unchanged goals whose original outcome is not `goal_rejected`. That gives
    main A 47, main B 52, R1b 1; by original outcome no proof 59, crash 26, proved 13, timeout 2.
    *Decision:* rejected goals are left out of the spot-check population, because a rejected
    goal never reaches the encoder and its rerun would check nothing.
- **Projection** (test machine, P = 1, SAT phase only):
  - **From the calibration pilot's per-stratum means: 3.4 h.** That is the pilot's time per goal
    minus its baselines, by run × tier × |H_main| bucket, plus the pilot's 0.29 s overhead per
    goal. Strata the pilot lacks use the tier mean (main B > 20, R1b 11–20).
  - From these 1,128 goals' own SAT-phase times in the full run: 6.4 h. The changed goals are
    harder than the pilot's average: 459 of the 1,028 crashed in the full run. The fix can also
    change times either way, so 3.4–6.4 h is the honest range.

### 10.7: merge rule (pre-registered before any rerun result exists)

Implemented in `eval/merge.py`, which writes `eval/final/results.jsonl` and
`eval/final/merge_report.txt`.

- **Final line per key.** Every one of the 6,300 keys of `eval/specs_full.jsonl` gets exactly one
  line, in that order.
  - `changed` keys: the rerun line, with the original line's baseline fields put back
    (`baselines`, `rss_before_baselines_mb`, `rss_after_baselines_mb`,
    `hwm_after_baselines_mb`). Every `solve_by_sat` field comes from the rerun, including the
    crash fields (`cause`, `last_N`, `phase`, `elapsed_s`). A changed key without a rerun line is
    an error.
  - `spot` keys: the original line stands. The rerun is the decision 5 check: the outcome must
    be the same, and when proved the N must be the same, unless either run's outcome is a
    resource limit (`crash`, `timeout`, `memout`). A failure stops the merge (exit 1) for
    investigation.
  - All other keys: the original line stands.
  - A decoder bug in the rerun stops the rerun, as always.
- **Code version.** Each final line gets `code_version: {source: full|rerun, commit}`.
  - Original lines: lines 1–773 of `eval/full/results.jsonl` come from `c3a3ec8` (start commit,
    recorded in the header as `6ef9ea2`); lines 774–4245 from `2394acf` (first decoder fix);
    lines 4246–6300 from `f35c182` (second decoder fix). `merge.py` checks the boundaries
    through the two recomputed decoder-bug goals, which open the second and third segments.
  - Rerun lines: the commit in `eval/rerun/header.json`.
- **Before/after counts for EVAL.md.**
  - "Before" is `eval/full/results.jsonl` as recorded; "after" is `eval/final/results.jsonl`.
  - EVAL.md gives the raw outcome table (per run and tier) and the proved-at-N table for both,
    plus a transition table (original outcome → final outcome) for the 1,028 changed goals.
  - Every other table, and every review population, uses "after".

### 10.7: acceptance of the fix (development machine)

- **`Test/run_all.sh`: exit 0** (`eval/fix_check3/run_all.log`).
  - M0 902/902.
  - M1 19/19: differentials 7,500 / 2,551 provable / 0 mismatches; with binders 7,500 / 2,346 / 0.
  - M4 unit 4/4.
  - M5 10/10: data differential 15,000 / 3,854 / 0.
  - `Test/M2.lean`, `M3.lean`, `M4Lean.lean`, `M5Lean.lean` and `M7Lean.lean` (R1, R2 and the
    new R3) all pass.
- **Named cases through the harness:** 36 of 36 identical to before the fix
  (`eval/fix_check2/named`) in outcome, N and skeleton (`eval/fix_check3/named`).
- **SAT phase alone (decision 4).** The existing spec field `baselines: false` (used by
  `eval/fix_check2/sat`) already does this: the shard skips the baselines and the warm-up
  `librarySearch`, writes no `baselines.jsonl`, and records `baselines: null`. Nothing else in the
  shard changes. Checked on 3 rerun specs (`eval/test_runs/satonly/`): no warm-up line, no
  `baselines.jsonl`, `baselines: null`. Outcome, N and skeleton equal the full run on all three
  (2 changed goals that were proved, 1 unchanged spot goal). No harness change was needed.
- **Regression (end of the 10.7 fix):** `Test/run_all.sh` exit 0 with the fix (M0 902/902,
  M1 19/19, M4 4/4, M5 10/10, M2/M3/M4Lean/M5Lean/M7Lean all pass, including R3). Named cases
  36/36 unchanged. Invariant check 0 failures over the whole corpus. Both forest dumps are
  deterministic.

### 10.7: the rerun on the test machine

- **First start, 21 November 13:43** (commit `3cd95d6`, kernel 7.3.4). Checks before the run
  passed (`eval/rerun_check/`): `Test/run_all.sh` exit 0; named cases 36/36 equal to
  `eval/fix_check3/named`; forest dump md5 `13ae01664c0a` (equal to the development machine).
- **Power loss, 21 November about 15:15** (battery drained, not plugged in). Shards 0 and 1 were
  done and pushed (100 goals); shard 2 had finished 23 goals and was running its 24th,
  `main:A/Std.DHashMap.Raw.get?_inter_of_not_mem_left` (markers up to N = 3 or later). After
  the outage the machine did not boot until a kernel/driver problem was worked around (kernel
  7.3.5 with `pcie_aspm=off pci=noaer modprobe.blacklist=nouveau`; rtw88 ASPM disabled). The
  evaluation does not use the GPU.
- **Recovery, 22 November** (no code changed). The filesystem had zero-filled the unflushed
  tails of three files: `results.jsonl` (146 NUL bytes), `started.jsonl` (124), `driver.log`
  (72). The originals are kept in `eval/rerun_check/powerloss/`.
  - The NULs were only at the ends of the files; everything before them was intact. The
    123 complete result lines are exactly the first 123 specs of `eval/specs_rerun.jsonl` in
    order, so no result was lost and no key is duplicated. Their outcomes so far: 74
    crash(oom), all also crash(oom) in `eval/full/`; 49 no proof ≤ 10, of which 2 were
    crash(oom) in the full run.
  - The NUL tails were removed. The 5 markers of the interrupted goal were dropped, so
    the goal runs again. *Decision:* a power loss is an external stop, not a property of the
    goal, so it is treated as the driver treats exit 7 (markers removed, goal rerun), not as
    the resume rule's `crash(unknown)`. The NUL line would also have made `drop_markers`
    raise on the first crash.
- **Checks redone after the reboot** (kernel 7.3.5, `eval/rerun_check/reboot/`): `Test/run_all.sh`
  exit 0; named cases 36/36 equal to `eval/fix_check3/named` in outcome, N and skeleton;
  forest dump md5 `13ae01664c0a` (peak 750 MB, 245 s). `vm.overcommit_memory` = 1; the user
  cgroup has the memory controller and a `systemd-run --user` scope with `MemoryMax=200M`
  killed a 600 MB allocation; Firefox closed, 6.6 GB available before the start.
- `eval/rerun/header.json` still records the first start (kernel 7.3.4). Goals from 124 on run
  under 7.3.5; this can change times, not the CNFs.
- **Rerun finished (recorded automatically by `Test/eval_rerun.sh`, 2026-11-22 22:11:43); tables to be checked.**

  | run | tier | goals | crash(oom) | no_proof_le_Nmax | proved | timeout(solver) |
  | --- | --- | --- | --- | --- | --- | --- |
  | main | A | 632 | 279 | 339 | 9 | 5 |
  | main | B | 453 | 162 | 211 | 78 | 2 |
  | r1b | B | 43 | 22 | 16 | 5 | 0 |
  
  Proved at N: 1: 46, 2: 19, 3: 15, 4: 5, 5: 6, 8: 1
  
  

- **Rerun: final record (test machine, 22 November).**
  - Machine: Intel i7-10510U (4 cores, 8 threads), 7,735 MiB RAM, 2 GiB swap, Arch Linux,
    systemd 262, `vm.overcommit_memory` = 1; cap 2,500 MB, P = 1, shard size 50, watchdog
    300 s, N_max 10, solver 20 s, loop 120 s (`eval/rerun/header.json`). Kernel 7.3.4 for
    goals 1–123, 7.3.5 after the outage.
  - Wall time: first driver 21 November 13:43:56 to the power loss at about 15:15 (about 1.5 h,
    123 goals); second driver 22 November 10:04:09 to 22:11:43 (12.13 h, 1,005 goals),
    exit 0. About 13.7 h in all, against the 3.4–6.4 h projection: 463 of 1,128 goals crashed
    on memory, and each memory crash costs a shard restart (Lean import) as well as the
    goal's time.
  - Completeness: 1,128 result lines for the 1,128 specs of `eval/specs_rerun.jsonl`; no key
    missing, duplicated or extra. No decoder_bug, solver_error or harness_error; every crash is
    `oom` (463), none `unknown`; 7 solver timeouts.
  - Outcomes (from `eval/rerun/STATUS.md`):

    | run | tier | goals | crash(oom) | no proof ≤ 10 | proved | timeout(solver) |
    | --- | --- | --- | --- | --- | --- | --- |
    | main | A | 632 | 279 | 339 | 9 | 5 |
    | main | B | 453 | 162 | 211 | 78 | 2 |
    | r1b | B | 43 | 22 | 16 | 5 | 0 |

    Proved at N: 1: 46, 2: 19, 3: 15, 4: 5, 5: 6, 8: 1.
  - **Spot check (decision 5): passes.** 100 spot goals, original outcome (`eval/full/`) →
    rerun outcome: no proof → no proof 59; proved → proved 13 (same N in all 13);
    crash → crash 23; timeout → timeout 2; crash → no proof 2
    (`main:A/Lean.Order.Option.monotone_bindM`, `main:B/String.Pos.startPos_lt_iff/3`);
    crash → timeout 1 (`main:B/BitVec.signExtend_neg_of_ne_intMin/21`). The three differences
    all involve a resource limit on the original run, so they are allowed. No failures.
  - Changed goals (1,028), original → rerun, for information (the merge and EVAL.md tables are
    done on the development machine): crash → crash 438; crash → no proof 19;
    crash → proved 2; no proof → no proof 486; no proof → proved 7; no proof → crash 2;
    no proof → timeout 1; proved → proved 70 (same N in all 70); timeout → timeout 3. No proof
    was lost. The 9 new proofs are all tier B, 8 at N = 1 and 1 at N = 2.
  - Not done here, as instructed: `eval/merge.py` was not run, `eval/full/` and EVAL.md are
    untouched, the 7d-1 reviews and 7c were not started.
- **Regression (end of the 10.7 rerun):** before the restart, `Test/run_all.sh` exit 0, named
  cases 36/36 equal to `eval/fix_check3/named`, forest dump md5 `13ae01664c0a` (equal to the
  development machine); the rerun ended with driver exit 0, 1,128/1,128 results, and the
  decision 5 spot check passing (0 failures).

### 7d-1: merge and reviews (development machine, 23 November 2026)

EVAL_PLAN §10.8 was added on 23 November 2026 with the owner's decisions after the rerun.
Machine: the same laptop as the test machine (Intel i7-10510U, 7,735 MiB, Arch Linux), now on
kernel 7.3.5. No filter, seed, sample size or limit was changed; no goal was rerun; the compiler,
encoder and decoder are unchanged.

- **Checks before the merge** (`eval-m7` at `aad549b`, after `git pull`; `lake build` and
  `lake build eval_corpus eval_run eval_numerals Test.EvalNamed`): `Test/run_all.sh` exit 0 (`eval/merge_check/run_all.log`): M0 902/902, M1 19/19
  (differentials 7,500 / 2,551 / 0 and 7,500 / 2,346 / 0), M4 4/4, M5 10/10 (15,000 / 3,854 / 0),
  and `Test/M2.lean`, `M3.lean`, `M4Lean.lean`, `M5Lean.lean`, `M7Lean.lean` (R1, R2, R3) pass.
  The named cases (`eval/merge_check/named`) are 36 of 36 equal to `eval/fix_check3/named` in
  outcome, N and skeleton.
- **Merge** (`python3 eval/merge.py`, exit 0; `eval/final/results.jsonl`,
  `eval/final/merge_report.txt`): 6,300 final lines for 6,300 specs, 1,028 changed keys,
  100 spot keys, spot check 100 pass, 0 fail (the three allowed differences are the ones
  recorded on the test machine). Every line has a `code_version`: full `c3a3ec8` 764,
  `2394acf` 2,895, `f35c182` 1,613; rerun `3cd95d6` 1,028.

  | run | tier | proved | no proof ≤ 10 | crash | goal rejected | timeout |
  | --- | --- | --- | --- | --- | --- | --- |
  | main | A | 140 | 1,722 | 807 | 272 | 59 |
  | main | B | 836 | 1,361 | 490 | 297 | 16 |
  | r1b | B | 88 | 121 | 59 | 28 | 4 |

  These equal the owner's preview. The 9 new proofs are the 9 the prompt names, with the same
  N (one at N = 2, eight at N = 1). Among them are the E1 goal that found the bug
  (`main:B/Std.Internal.List.Const.map_insertEntry_perm_filter_map/15`, N = 2) and the three R7
  cases marked `probable_bug` (`…Raw.Const.toArray_eq_toArray_map_toListModel/7`,
  `…Raw₀.Const.get!_emptyWithCapacity/31`, `…Impl.Const.toArray_map/18`, all N = 1). All four
  are confirmed. No proof was lost; the 70 changed goals proved before keep their N.
- **Report (`eval/report.py`, 10.7 decision 7 and the merge rule).**
  - Every table and every review population reads `eval/final/results.jsonl`. `eval/full/` is
    read only by the new section "Effect of the type-template fix".
  - That section gives the raw outcome table per run and tier before and after, proved-at-N
    before and after, the transition table of the 1,028 changed goals, the 9 new proofs, the
    spot check, and the caveat of 10.8 decision 3. 438 changed goals crashed on memory both
    times, so the fix's effect on them is not measured. Three changed goals went from no proof
    to a resource limit: `main:A/Std.DTreeMap.Equiv.inter_congr` (solver timeout),
    `main:B/StateT.run_map/1` and `main:B/StateT.run_map/2` (memory crash at N = 10).
  - The run description covers both runs: the full run's three commits (`c3a3ec8`, recorded as
    `6ef9ea2`; `2394acf`; `f35c182`) and the rerun's commit `3cd95d6`, machine and kernel note.
  - The data checks cover `eval/final/`: 6,300 keys with exactly one line, none missing,
    duplicated or extra; 0 lines without a `code_version`; the rerun lines are exactly the
    `changed` keys.
  - The R1 text computed the crash count from the data instead of the hard-coded 1,375 (now
    1,356).
  - *Bug fixed (it was there before this stage):* the R2 table of compiler reasons sorted its
    rows by count alone and broke ties in `set` order. Python's hash randomisation changes that
    order, so two EVAL.md runs could differ. Ties now sort by name; EVAL.md is byte-identical
    under `PYTHONHASHSEED` 1, 12345 and unset.
  - Review records are counted only if their goal is in the current sample.
    `eval/reviews/before_fix/` is never read, nor are `*.evidence.jsonl` files.
- **Samples (10.7 decision 8, 10.8 decision 2).** The pre-fix sample files, `r2_unexplained.jsonl`,
  `r7_soft_completeness.jsonl` and `e1_sbe_wins.evidence.jsonl` were moved with `git mv` to
  `eval/reviews/before_fix/`. Their records are kept as they were and are superseded: nothing
  there is counted. `python3 eval/report.py samples` redrew the samples with the same seeds.
  The result equals the owner's preview:

  | review | population | sample | kept from before | kept, forest changed | new |
  | --- | --- | --- | --- | --- | --- |
  | §3.3 unexplained (seed 70101) | 770 | 50 | 11 | 3 | 39 |
  | R7 oracle-in-class (seed 70102) | 151 | 100 | 69 | 15 | 31 |
  | E1 `solve_by_elim` wins (seed 70103) | 1,586 | 50 | 17 | 5 | 33 |
  | `solve_by_sat` only | 89 | 89 | – | 9 | 89 (not started) |

  - Reused unchanged with `"reused": true`: 8 R2 and 54 R7 reviews (kept goals whose forest did
    not change). Every other sampled goal was reviewed afresh: 42 R2, 46 R7, all 50 E1, all 89
    `solve_by_sat`-only.
  - Kept goals whose forest changed (3 R2, 15 R7, 5 E1) have a `class_change` field. In all 23
    the class is unchanged: the oracle (or `solve_by_elim`) term and its mismatch positions are
    the same as before, and the fix changes only type templates. For the three R7 cases whose
    class rests on typing or levels (`get!_diff_of_not_mem_left/1`, `getKey_insertIfNew/1`:
    `autoParam`; `TreeSet.Raw.get?_union/0`: levels), `diag` was rerun after the fix and gives
    the same answer.
- **Review tools.**
  - `eval_numerals inspect nosbe` gave the oracle term, its mismatches and heads for every fresh
    R2, R7 and `solve_by_sat`-only goal. `inspect sbe` gave `solve_by_elim`'s term for the 38
    E1 goals without pre-fix evidence, and its error for one `solve_by_sat`-only goal.
  - *Decision:* `eval_numerals diag` (one encode and solve at one N, as run, with the static
    filter off and with types forgotten) was used, as in 7d-1, only where the evidence did not
    settle the class: 8 R7 goals (`eval/reviews/r7_soft_completeness.jsonl`,
    `evidence.diag`). It is review evidence and replaces no result. I read "do not rerun any
    goal" as excluding any new result line, not this tool; if the owner reads it otherwise,
    those 8 classes rest on the oracle evidence and the 7d-1 diag of the same classes.
  - New: `eval/reviews/sbe_model.lean`, minimal statements (no corpus goal) that show how
    like-for-like `solve_by_elim` behaves (T1–T8, output below).
- **Review counts per class.**
  - §3.3 unexplained (50; before the fix → after):

    | class | before | after |
    | --- | --- | --- |
    | definitional unfolding at a proof position | 40 | 43 |
    | field of a structure or class hypothesis | 5 | 4 |
    | instance needed | 1 | 2 |
    | definitional typing: unfolding a type family (SPEC 2.4) | 1 | 1 |
    | universe levels up to level arithmetic (SPEC 2.4) | 1 | 0 |
    | a clause variable's value is a proof | 1 | 0 |
    | definitional typing: `autoParam` wrapper (SPEC 2.4) | 1 | 0 |

  - R7 (100):

    | class | before | after |
    | --- | --- | --- |
    | instance needed | 54 | 54 |
    | definitional unfolding at a proof position | 14 | 18 |
    | definitional typing: `autoParam` wrapper (SPEC 2.4) | 10 | 12 |
    | β-reduction needed after instantiation (SPEC 2.4) | 3 | 3 |
    | instance mismatch up to unfolding | 3 | 3 |
    | computation: `decide … = true` | 2 | 3 |
    | definitional typing: unfolding a type family (SPEC 2.4) | 4 | 2 |
    | universe levels up to level arithmetic (SPEC 2.4) | 3 | 2 |
    | a clause variable's value is a proof | 3 | 2 |
    | internal helper lemma needed | 1 | 1 |
    | probable bug (type template) | 3 | 0 |

  - E1 (50, all classified; the first pass had classified none per goal): definitional
    unfolding or instance unification 33 (a definition 25, instances 5, numerals 2, η 1); a
    constant our compiler rejects 17 (`propext` 7, `congrArg` 6, and one each of the private
    `AssocListIterator.finitenessRelation`, `LawfulMonad.bind_pure_comp`,
    `List.countP_cons_of_neg`, `Std.DTreeMap.Const.getKey!_alter_self`, all "not first order"
    or "clause variable as head symbol"); proof size 0; probable bug 0; other 0. The primary
    class is the first obstacle in `solve_by_elim`'s own term: a definitional position first,
    otherwise a rejected constant. 16 of the 33 definitional terms also use a rejected constant.
    *New detail (no new class):* "η" for `instLawfulCommIdentityUInt32HOrOfNat/6`, where
    `HOr.hOr` must match `fun x1 x2 => x1 ||| x2`. It is none of the five kinds the prompt lists.
  - `solve_by_sat` only (89; like-for-like `solve_by_elim` failed on 65, ran out of heartbeats on
    24, `max_rec_depth` 0):

    | reason | detail | failed | heartbeats |
    | --- | --- | --- | --- |
    | other, explained | `↔`/`∧` projection | 50 | 13 |
    | depth | more than 9 steps | 10 | 2 |
    | its budget | heartbeats on a proof within the step bound | 0 | 9 |
    | backtracking order | `constructor` commits to `Or.inl` | 3 | 0 |
    | metavariables shared between subgoals | instance argument fixed only by the premises | 1 | 0 |
    | other, explained | built witness | 1 | 0 |

    *New details under "other, explained"* (recorded here as the prompt asks): "`↔`/`∧`
    projection" and "built witness".
- **How like-for-like `solve_by_elim` searches** (Lean 4.36 source,
  `Lean/Meta/Tactic/SolveByElim.lean` and `Backtrack.lean`, checked by
  `eval/reviews/sbe_model.lean`). These facts decide the `solve_by_sat`-only classes.
  - It tries the local hypotheses first, then `H` in order, each with `MVarId.apply` at default
    transparency, depth-first with full backtracking. `intro` and `constructor` run only as the
    discharger, when no alternative succeeds.
  - `maxDepth := 10` is one budget of steps for the whole search, not a tree depth. Every
    `apply`, every `intro` and every `constructor` call takes a step. Instance subgoals closed by
    `inferInstance` and goals already assigned are free. `run` throws when the fuel reaches 0,
    before it checks for an empty goal list, so at most 9 steps succeed (T1: 8 intros + 1
    closes, 9 + 1 fails).
  - The harness calls it with `introNP nctx`, so Tier A goals (`nctx = 0`) pay a step for every
    binder of the statement, implicit and instance binders included. Tier B goals get their
    context binders free (T1, T7).
  - It never splits `↔` or `∧`: `Iff.mp`/`mpr` and `And.left`/`right` are not in `H_main`, and
    `apply` uses a lemma only as stated (T2, T3). `solve_by_sat` has these projections as
    built-in rules.
  - `constructor` takes the first constructor that applies and does not backtrack over the
    others, so `Or.inr` is never tried (T4, T5).
  - Step counts per goal come from the proof skeleton: the outer binders beyond `nctx`, plus
    inner λ binders, plus N, minus instance leaves (`inst…@g`). They are recorded in
    `sbe_steps`.

  `eval/reviews/sbe_model.lean` output (`lake env lean eval/reviews/sbe_model.lean`):

  ```
  T1 k=7 intros + 1: closed: fun a b c d e f g => Eq.refl a
  T1 k=8 intros + 1: closed: fun a b c d e f g h => Eq.refl a
  T1 k=9 intros + 1: failed: failed
  T1 k=9, 9 introduced by the harness (nctx), + 1: closed: fun a b c d e f g h i => Eq.refl a
  T2 Iff.mpr of an H lemma: failed: failed
  T3 And.left of a hypothesis: failed: failed
  T4 Or.inr, no H: failed: failed
  T4b Or.inl, no H: closed: fun p a => Or.inl a
  T5 exists_or_eq_right: failed: failed
  T6 eq_trans_true, H_main: heartbeats
  T6b same goal, hyps introduced, H_main: closed: fun p q a a_1 => Eq.symm (Eq.symm (Eq.symm (Eq.symm (Eq.symm (Eq.symm (Eq.trans a a_1))))))
  T6c same goal, hyps introduced, H = [Eq.trans]: closed: fun p q a a_1 => Eq.trans a a_1
  T6d same goal, hyps introduced, H = [Eq.trans, Eq.symm]: closed: fun p q a a_1 => Eq.trans a a_1
  T7 Int.le_trans chain, 8 binders (Tier A): failed: failed
  T7b same, binders introduced: closed: fun a b c d a_1 a_2 a_3 a_4 =>
    Int.le_trans (Int.mul_le_mul_of_nonneg_right a_1 a_3) (Int.mul_le_mul_of_nonneg_left a_2 a_4)
  T8 chain/4 context, nctx 15: failed: failed
  T8b smaller context: failed: failed
  apply failed: failed to synthesize
    String.Slice.Pattern.Model.PatternModel ?pat
  apply (synthAssignedInstances := false) failed: failed to synthesize
    String.Slice.Pattern.Model.PatternModel ?pat
  ```
- **Stop rule.** No review found a probable completeness or soundness bug. The places a bug
  could hide are syntactic oracle terms whose heads are all accepted. Each one was resolved:
  - the `t.wf` goals: `autoParam`, typed UNSAT and SAT with types forgotten;
  - `ExtHashMap.contains_insertIfNew/0`: β after instantiation;
  - `ExtTreeSet.get?_union/0` and `TreeSet.Raw.get?_union/0`: the head's level `max ?u ?v`
    against `u`, UNSAT even with types forgotten, so head matching, which SPEC 2.4 leaves out of
    reach;
  - `HEq.refl h`: a proof value.
- **Surprising.**
  - `Std.Internal.List.getKeyD_insertList_of_mem/3` was in both pre-fix R2 and R7 as "universe
    levels up to level arithmetic (SPEC 2.4)". The fix proves it at N = 1, so it was this bug
    all along. The 7d-1 stop note's sentence "the other level cases … are not this bug" was wrong
    for it. Its old note already said "SAT with types forgotten", which points to typing, not
    to head matching. The two level cases left (`get?_union/0` for `TreeSet.Raw` and
    `ExtTreeSet`) are UNSAT with types forgotten and are not the bug.
  - The E1 population fell by only 2 (1,588 → 1,586), yet the redrawn sample keeps only 17 of
    its 50 goals. That is the instability of `random.Random(seed).sample` that 10.8 decision 2
    describes.
  - Like-for-like `solve_by_elim` is weaker on Tier A than its configuration suggests. As
    called by the harness, every binder of a Tier A statement costs one of its 9 steps. 12 of
    the 89 `solve_by_sat`-only goals are lost to depth this way, almost all Tier A (11 of 12).
    T7 closes the same proof when the binders are introduced first. This is a property of the
    pre-registered baseline, not a change to it; 7d-2 should take it into account when it reads
    R4.
  - 63 of the 89 `solve_by_sat`-only proofs use an `↔` or `∧` projection, which
    `solve_by_elim` cannot build with `H_main` alone.
- **Regression (end of the merge and 7d-1 reviews):** `Test/run_all.sh` exit 0 (M0 902/902, M1 19/19, M4 4/4,
  M5 10/10, M2/M3/M4Lean/M5Lean/M7Lean pass); named cases 36/36 equal to `eval/fix_check3/named`;
  `merge.py` exit 0 with spot check 100/0; EVAL.md regenerated three times (two hash seeds and
  unset) byte-identical (md5 83517dba4e70).

### 7c: synthetic scaling and the 4.2 pilot (EVAL_PLAN §4, §10.9)

EVAL_PLAN §10.9 was added on 23 November 2026. Machine: Intel i7-10510U, 7,735 MiB, Arch Linux,
kernel 7.3.5, `vm.overcommit_memory` = 1 (the same laptop as 7b and 7d-1).

#### 4.2 set-up, committed before any 4.2 run

Written by `python3 Test/eval_scaling_real.py setup` from `eval/final/`, `eval/specs_full.jsonl`,
`eval/corpus_hcompile.jsonl` and `eval/scaling_pool_all.jsonl` (`eval_pool pool`). Running it twice
gives byte-identical files.

| file | lines | md5 |
| --- | --- | --- |
| `eval/scaling_pool_all.jsonl` (header + every filtered Tier A theorem, with its verdict) | 48,013 | `580e34c23086` |
| `eval/scaling_pool.jsonl` (the accepted pool, with clause-head symbols) | 33,617 | `1fba2b02aeee` |
| `eval/scaling_goals.jsonl` (the 50 goals, bucket, rank, S, pool sizes) | 50 | `99041d07b319` |
| `eval/specs_scaling.jsonl` (the 550 runs) | 550 | `6e78d1675b12` |
| `eval/specs_scaling_pilot.jsonl` (the 44 pilot runs, decision 10) | 44 | `c84515887c0b` |

- **Hash ranking (10.8 decision 4; 10.9 decisions 1 and 5), fixed here.** An item's rank key is the
  SHA-256 hex digest of the UTF-8 string `"<seed>:<item>"`. Items are sorted by that digest, with
  ties (none expected) broken by the item. For a goal the item is its key (seed 70301); for a
  distractor it is `"<goal key>:<constant name>"` (seeds 70302 random, 70303 near).
- **Goals (decision 1).** The population is 976 main-run goals proved in `eval/final/`. By proved N:
  1: 553, 2: 193, 3–4: 162, 5+: 68, as in §10.9. Taking 12, 12, 13 and 13 gives 50 goals:
  N = 1: 12 B; N = 2: 2 A, 10 B; 3–4: 5 A, 8 B; 5+: 7 A, 6 B.
- **Pool (decision 2).**
  - `eval_pool pool` reapplies §2.1's filters with a verbatim copy of `tierAReject`, and finds the
    same counts as `corpus_stats.txt` (117,002 constants, 48,012 kept).
  - It compiles each kept theorem on its own against the goal `True`, as
    `eval_run verify-removed` does. 33,617 are accepted.
  - Against `eval/corpus_hcompile.jsonl`, over every (goal, constant) verdict on a constant in
    the pool, main and R1b: **29,426 agree, 0 disagree.**
- **Exclusions (decision 3).** Each goal's `H_main` and its `thm` (own declaration for Tier A,
  source theorem for Tier B).
- **Near (decision 4).**
  - S is the predicate symbols of the root target (goal position 0) and of the heads of every
    clause compiled from the accepted `H_main`, from `eval_pool syms`. Data clauses count, with
    their result type as head (`c:Nat` for one goal). `app` is removed.
  - A pool member is near if a head of any of its clauses has a symbol in S.
  - Near pool per goal: median 24,906, minimum 24, maximum 29,354.
  - Two goals have fewer than 32 near candidates (24 each):
    `main:B/Std.DTreeMap.Raw.Equiv.constGetEntryGED_eq/1` and
    `main:B/Std.DTreeMap.Internal.Impl.get!_insertMany_list_of_contains_eq_…`. Their near runs at
    k = 32 use all 24 (`k_actual` = 24).
  - *Observation, not a change:* 31 of the 50 goals have `c:Eq` in S, and about 74% of the pool
    has an `Eq` head. For those goals, "near" as decision 4 defines it is close to "random".
    Only goals with a specific predicate (`…Impl.WF`, `SPred.entails`, `List.Perm`, …) get a
    small, truly near pool.
  - *Correction (24 November 2026, 7d-2, EVAL_PLAN §10.10 decision 1):* the count above is wrong.
    `eval/scaling_goals.jsonl` gives **35** of the 50 goals with `c:Eq` in S (19 with S = {`c:Eq`}
    alone, 16 with other symbols too). The 31 could not be traced to any field of the file; it was
    not used in any computation, and nothing else in this section depends on it.
- **Runs (decision 6).**
  - `specs_scaling.jsonl` has 11 specs per goal: `scale:none:0:<goal>`, and
    `scale:<mode>:<k>:<goal>` for k ∈ {2, 4, 8, 16, 32}.
  - `H` is the goal's spec `H` (H_main, in `specs_full.jsonl` order) followed by the distractors
    in rank order. Fields: `nmax` = `orig_N` = the proved N, `orig_outcome` = `proved`,
    `distractors`, `k`, `k_actual`, `mode`, `baselines: false`.
  - The pilot is the rank-0 goal of each bucket, 4 × 11 = 44 specs:
    `main:B/Int32.toInt8_not/10` (N = 1), `main:B/UInt16.sizeOf/18` (N = 2),
    `main:B/Nat.exists_testBit_of_ne_zero/1` (N = 3), `main:B/Nat.lcm_div/28` (N = 5).
- **Harness (decisions 6, 7 and 9), `Test/EvalRun.lean`.**
  - Optional spec fields: `nmax` (the N loop's bound, default 10), `distractors` (watched in
    the decoded term: `distractors_used`), and `orig_N`, `orig_outcome`, `k`, `mode`.
  - With `orig_N` set, the record adds `below_original` and `feasible` (proved at N ≤ `orig_N`),
    and the shard applies decision 9's stop rules, exiting 6, which the driver now stops on:
    - an outcome other than proved, timeout or memout within the limits is a monotonicity
      violation;
    - a k = 0 run whose outcome or N differs from `eval/final/`, unless either is a resource
      limit, also stops.
  - A driver-written crash record is a resource limit (memory or watchdog).
  - `eval_run sizes` gives decision 7's `countOnly` sizes at `nmax`, in its own processes, so
    sizes exist even for runs that crash.
  - *Check:* the 36 named cases with the changed harness (`eval/c7_check/named_after`) equal the
    run before the change (`eval/c7_check/named`) in every field except times and memory, per-N
    sizes included.

#### Checks before 7c

- `git pull` on `eval-m7` (already up to date), then `lake build` and
  `lake build eval_corpus eval_run eval_numerals Test.EvalNamed`.
- `vm.overcommit_memory` = 1. The user cgroup has the memory controller, and a
  `systemd-run --user` scope with `MemoryMax=200M` killed a 600 MB allocation. 5.5 GB was
  available.
- `Test/run_all.sh` exit 0 (`eval/c7_check/run_all.log`; M0 902/902, M1 19/19, M4 4/4, M5 10/10,
  M2/M3/M4Lean/M5Lean/M7Lean pass).
- Named cases 36/36 equal to `eval/fix_check3/named` in outcome, N and skeleton
  (`eval/c7_check/named`).

#### `countOnly` (§10.9, 4.1 decision 1): the only encoder change of milestone 7

- **Change.** `EncodeOptions.countOnly` (default false) is passed to the CNF builder. `addClause`
  does all its constant folding and counting as before and only skips the final push, so
  `cnf.clauses` stays empty. `CNF.nClauses` counts every clause and `CNF.numClauses` returns it.
  `addClause` is the only place clauses are added; the forest's own `clauses` are a different
  structure. With `countOnly` off, nothing changes.
- **Test** (`Test/CountOnly.lean`, `test_countonly`, now in `Test/run_all.sh`). On every SPEC 7.3
  instance (the `bench` forests with 1, 5 and 9 lemmas at N = 5, 8, 12; L1 at N = 5; D3 at N = 3),
  with all refinements on and all off, it compares a full encode with a `countOnly` encode:
  variables, total clauses, every family's count and the family order, and checks that the count
  stores no clause.
  - **22 of 22 equal** (`eval/c7_check/countonly.log`).
  - The full encodes reproduce SPEC 7.3's published "before" and "after" counts exactly (for
    example 553,199 variables and 5,126,687 clauses at 9 lemmas, N = 12, all on).
  - `table73` and `leanGoal` moved unchanged from `Test/Bench.lean` to `Test/BenchForests.lean`,
    so that the test can import them.

#### 4.1 synthetic families and grid (4.1 decisions 2 and 3)

- **Families** (`Test/Synth.lean`, generated by `Test/gen_synth.py`, test-only `axiom`s in
  namespace `Synth`; the library never imports it). Each family has 32 distractors
  `monoᵢ : ∀ m n, R m n → R (f m) (f n)`, and k takes the first k.
  - S: one `s : Nat → Nat`, `≤` on `Nat`.
  - T1: distinct `fᵢ : Nat → Nat`.
  - T2: distinct structures `Cᵢ` (`val : Nat`), each with its own `instance : LE Cᵢ`, and
    `fᵢ : Cᵢ → Cᵢ`.
  - T3: distinct `Pᵢ : Nat → Nat → Prop` and one shared `s`.
  - *Decision:* §4.1 does not say what `f` is in T3. One shared `s` was chosen, so that only the
    predicate varies between distractors.
- **Tactic first** (`Test/SynthTactic.lean`, `eval/c7_check/synth_tactic.log`).
  `solve_by_sat [Nat.le_trans] (nodes := 5)` proves the k = 0 chain, and also k = 4 for each
  family. All are kernel-checked; `#print axioms` shows no axiom, so the distractors are not
  used.
- **Grid** (`Test/eval_scaling.py` → `Test/EvalScaling.lean`, `eval_scaling cell …`).
  - The goal is L1 (`leanGoal "L1"`) with H = `Nat.le_trans` followed by the first k distractors,
    compiled by `compile`.
  - 4 families × k ∈ {0, 4, 8, 16, 32} × N ∈ {5, 8, 12} × the five configurations = 300 cells,
    each in its own process under the 2.5 GB cap, counted with `countOnly`.
  - The header and every line record commit `49cd3c6`, the configuration's options and the
    limits.
  - All 300 counted. No constant was rejected. Peak 493 MB; the largest cell, S k = 32 N = 12
    `no_static`, has 75.4 million clauses (about 55 s).
  - "none" is `EncodeOptions.allOff`, the milestone 6 refinements; static typing stays on, as in
    the plan's list.
- **Full-encode check (decision 1)** (`eval/scaling_synthetic.fullcheck.jsonl`). Every cell was
  also encoded in full under the cap, in ascending k per (family, configuration, N): **290 equal,
  10 memout, 0 different.**
  - The largest equal cell has 43.6 million clauses (peak about 1.5 GB).
  - The memouts are k = 32, N = 12 in S and T3, all five configurations, 72–75 million clauses.
  - *Fix:* these ended with exit −15. The journal shows "The kernel OOM killer killed some
    processes in this unit … Failed with result 'oom-kill'", after which systemd stops the scope
    with SIGTERM. The script first recorded them as `error -15`; they are relabelled `memout`
    with a note, and `Test/eval_scaling.py` now classifies −15 as memout.
- **What the grid shows** (R5 in EVAL.md has the tables).
  - **S** reproduces SPEC 7.3's shape. The growth exponent in k (log(c₃₂/c₈)/log 4) is 1.91–1.93,
    and groundness plus decomposition is 94–97% of the CNF at k = 32.
  - **T1** has decomposition 32× smaller than S (403,200 against 12,950,784 at k = 32, N = 8),
    but groundness is as large (15.6 M), so the exponent is still 1.80–1.83. The decomposition
    drop is not pair pruning. Decomposition pairs exist only between rigid objects with the same
    head symbol, and distinct `fᵢ` are never paired (3,840 pairs against 130,816 in S), so pair
    pruning has nothing left to prune.
  - **T2** is where typing acts. Groundness falls 30× against S (489,752 at k = 32, N = 8), the
    exponent is 1.15–1.35, and groundness plus decomposition falls to 32–51% at k = 32.
    - A grounding candidate whose closed type differs from the variable's (`Cᵢ` against `Nat`
      or `Cⱼ`) is dropped by static typing. With static typing off, candidate pruning drops it
      instead, since the types do not unify apart.
    - Every one of the five configurations keeps at least one of the two on. So the grid cannot
      say how much each contributes alone, and T2's counts are the same in all five except
      frame pruning and symmetry breaking.
  - **T3** has matching 22× smaller than S (44,800 against 994,560), because the compile-time
    matching filter separates the `Pᵢ`. But decomposition and groundness are exactly those of
    S, since all of T3's templates share `s` and `Nat`, so T3 is 99% groundness plus
    decomposition.
  - **Refinements.** In all 300 cells `no_candidate` and `no_pair` equal `all` exactly.
    - Pair pruning finds nothing because pairs are formed only within one head symbol, and
      those always unify apart here.
    - Candidate pruning only ever acts together with static typing (T2).
    - `none` differs from `all` only in links (frame pruning) and symmetry breaking, under 1%.
    - `no_static` adds 1.8–2.6% in S and T3 (`typing` = 291,584 at k = 32, N = 8, with slightly
      more matching, decomposition and groundness) and leaves T1 and T2's totals unchanged. I
      have not traced which objects cause the increase in S and T3; it is not needed for R5,
      and the decision 1 check covers `no_static` like every other configuration.
  - **Against SPEC 7.3** (S at k = 0, 4, 8 against 1, 5, 9 lemmas). S is larger by 0.1–16% in
    variables and 2.1–16% in clauses, and the gap shrinks as k and N grow. The cause is the
    compile path:
    - the compiled atom is `c:LE.le(lvl:zero, c:Nat, c:instLENat, x, y)` instead of the untyped
      `le(x, y)`;
    - so the forest has 3 ground objects (`lvl:zero`, `Nat`, `instLENat`) where `bench` has 0,
      and the label width is W = 14 instead of 12;
    - every slot gets 3 more grounding candidates, and every label equality 2 more bits.
    The structural families (node assignment, tree shape, context, symmetry breaking) are
    identical. The overhead is fixed per node, so its share falls as decomposition and
    groundness grow with k.
    - The type templates are real (`Nat` for every variable), but all are closed and equal. So
      no typing clause and no type-template rigid object is emitted (`typing` = 0,
      `typeRigid` = 0); the typing clause is not a source of difference here.
    - k = 0 at N = 5 equals SPEC 7.3's L1 row exactly (1,377 variables; 19,590 → 16,523
      clauses), as it must: it is the same goal through the same path.

#### 4.2 pilot (decision 10): `eval/scaling_pilot/`

- **Run.** `python3 Test/eval_driver.py run eval/specs_scaling_pilot.jsonl eval/scaling_pilot`,
  commit `187d96c`, alone on the machine, with the full run's limits: solver 20 s, N loop 120 s,
  watchdog 300 s, 2.5 GB, P = 1. 44 runs in 682 s of wall time, driver exit 0.
  - 38 proved and 6 memory crashes (shard OOM, recorded by the driver as resource limits).
  - **No stop rule fired.** Every run within the limits proved its goal at the original N. The
    four k = 0 runs equal `eval/final/` in outcome and N. No decoder bug.
  - No proof used a distractor, and none was found below the original N.
- **Sizes (decision 7).** `python3 Test/eval_sizes.py eval/specs_scaling_pilot.jsonl
  eval/scaling_pilot/sizes.jsonl`: `countOnly` at the original N for all 44, including the 6
  that crashed. 446 s in all, peak 818 MB. Every distractor was accepted (|H accepted| = |H_main|
  + k), as the pool is the accepted pool.

  Clauses at the original N:

  | goal (orig N) | mode | k = 0 | 2 | 4 | 8 | 16 | 32 |
  | --- | --- | --- | --- | --- | --- | --- | --- |
  | `Int32.toInt8_not/10` (1) | random | 733 | 8,177 | 8,677 | 17,592 | 108,187 | 1,344,570 |
  | `Int32.toInt8_not/10` (1) | near | 733 | 3,765 | 51,900 | 267,594 | 487,794 | 4,155,688 |
  | `UInt16.sizeOf/18` (2) | random | 3,234 | 77,612 | 88,220 | 514,009 | 2,378,504 | 9,211,393 |
  | `UInt16.sizeOf/18` (2) | near | 3,234 | 49,962 | 130,671 | 568,179 | 2,020,556 | 11,231,230 |
  | `Nat.exists_testBit_of_ne_zero/1` (3) | random | 6,060 | 15,603 | 109,410 | 271,011 | 5,870,559 | 20,106,942 |
  | `Nat.exists_testBit_of_ne_zero/1` (3) | near | 6,060 | 29,334 | 174,540 | 799,149 | 1,718,277 | 9,377,937 |
  | `Nat.lcm_div/28` (5) | random | 913,786 | 1,549,261 | 2,438,441 | 4,914,502 | 10,278,392 | 65,058,968 |
  | `Nat.lcm_div/28` (5) | near | 913,786 | 3,856,611 | 16,239,227 | 23,085,557 | 62,320,777 | 338,229,611 |

- **Outcomes** (time in s; crash: the driver's elapsed time, which includes the shard restart).
  - `Int32.toInt8_not/10` (N = 1): all 11 proved at N = 1, 0.15–8.9 s.
  - `UInt16.sizeOf/18` (N = 2): all 11 proved at N = 2, 0.26–27.4 s.
  - `Nat.exists_testBit_of_ne_zero/1` (N = 3): 10 proved at N = 3, 0.43–36.6 s. random 32 crashed
    (oom at N = 3, 41.6 s; 20.1 M clauses at N = 3).
  - `Nat.lcm_div/28` (N = 5): k = 0 proved (4.8 s); random 2–16 proved (8.3–45.8 s); near 2
    proved (22.7 s). random 32 crashed at N = 3 (45.1 s, 65 M clauses at N = 5). near 4, 8, 16 and
    32 crashed at N = 5, 4, 3 and 2 (125.8, 66.7, 55.6 and 66.7 s).
  - Feasible k (decision 8; in all four cases the largest k with every smaller k feasible equals
    the largest feasible k):

    | goal | random | near |
    | --- | --- | --- |
    | `Int32.toInt8_not/10` | 32 | 32 |
    | `UInt16.sizeOf/18` | 32 | 32 |
    | `Nat.exists_testBit_of_ne_zero/1` | 16 | 32 |
    | `Nat.lcm_div/28` | 16 | 2 |

- **Projection for the full 550 runs.** Each pilot run's time is multiplied by the number of goals
  in its bucket (12, 12, 13, 13). The crash times already include the restart: the sum of run
  times is 675.5 s against 682 s of wall time.
  - **2.4 h for the runs, plus 1.6 h for the sizes pass, about 4 h in all.**
  - By bucket: 1: 0.05 h, 2: 0.22 h, 3–4: 0.41 h, 5+: 1.74 h.
  - By mode: none 0.02 h, random 0.85 h, near 1.54 h.
  - By k: 0: 0.02, 2: 0.12, 4: 0.51, 8: 0.37, 16: 0.50, 32: 0.89 h.
  - Bucket × mode × k, in minutes:

    | bucket | mode | k = 2 | 4 | 8 | 16 | 32 |
    | --- | --- | --- | --- | --- | --- | --- |
    | 1 | random | 0.0 | 0.0 | 0.0 | 0.1 | 0.6 |
    | 1 | near | 0.0 | 0.1 | 0.1 | 0.2 | 1.8 |
    | 2 | random | 0.1 | 0.1 | 0.3 | 1.2 | 4.5 |
    | 2 | near | 0.1 | 0.1 | 0.3 | 1.0 | 5.5 |
    | 3–4 | random | 0.1 | 0.2 | 0.5 | 4.4 | 9.0 |
    | 3–4 | near | 0.1 | 0.2 | 0.7 | 1.3 | 7.9 |
    | 5+ | random | 1.8 | 2.8 | 5.7 | 9.9 | 9.8 |
    | 5+ | near | 4.9 | 27.3 | 14.5 | 12.0 | 14.5 |

    k = 0 (minutes): 0.0, 0.1, 0.1 and 1.0 for buckets 1, 2, 3–4 and 5+.
  - **Uncertainty.** Each bucket's estimate rests on one goal, and the pilot goals have small
    H_main (1, 1, 1 and 3). Their buckets reach 2, 4, 11 and 10, and bigger H_main means bigger
    CNFs and more memory crashes, so the projection is probably low for buckets 3–4 and 5+. The limits bound it: a run that hits the 120 s
    loop limit costs about 130 s with the restart, so even if all 550 did, the run would take
    about 20 h. Both the projection and that bound are under decision 10's threshold of about
    24 h, so **no reduction is proposed**.
- **Not done, as instructed:** the full 4.2 run. R6 in EVAL.md stays pending.
- **EVAL.md.** R5 is written by `eval/report.py` from `eval/scaling_synthetic.jsonl` and its
  full-check file; R6 stays pending. Byte-identical under `PYTHONHASHSEED` 1 and 777 (md5
  `091bacff8f41`).
- **Regression (end of 7c 4.1 and the 4.2 pilot):** `Test/run_all.sh` exit 0 with the countOnly
  test (`eval/c7_check/run_all_after.log`: M0 902/902, M1 19/19, M4 4/4, M5 10/10, countOnly
  22/22, M2/M3/M4Lean/M5Lean/M7Lean pass). The named cases with the changed harness are 36/36
  identical to the run before the change, and equal to `eval/fix_check3/named`. The full-encode
  check is 290 equal, 10 memout, 0 different. The pilot ended with driver exit 0 and no stop
  rule fired.

### 7c: the full 4.2 run (EVAL_PLAN §4.2, §10.9; 23 November 2026)

- **Approval and run.** The owner approved the full run after the pilot with no reduction. It ran on
  this machine (Intel i7-10510U, 4 cores / 8 threads, 7,735 MiB, kernel 7.3.5-arch1-1,
  `vm.overcommit_memory = 1`), from a clean tree at `814c522`, with the pre-registered specs
  (`eval/specs_scaling.jsonl`, md5 as committed) and the 7b limits. `eval/scaling_full_run.sh` ran
  the driver and then the sizes pass, detached; its log is `eval/scaling_full_driver.log`.
  - Runs: 12:03:48 to 14:59:26, 2 h 56 min (pilot projection 2.4 h), driver exit 0.
  - Sizes (`countOnly` at the original N, decision 7): 14:59 to 19:46:42, 4 h 47 min (pilot
    projection 1.6 h), exit 0, 550 of 550 `ok`, none hit the cap. The large near-mode cells
    (up to 3.26 × 10⁹ clauses, almost all decomposition) are slow to count even without storing
    clauses; that is where the projection was low.
  - Total 7 h 43 min against the projected ~4 h; the uncertainty note of the pilot (small H_main in
    the pilot goals) was right.
- **Completeness.** `results.jsonl` and `sizes.jsonl` each have exactly one line for each of the 550
  spec keys: none missing, duplicated or extra. The 44 pilot keys have the same outcome and N in the
  full run as in the pilot.
- **Stop rules.** None fired (no shard exit 6, no `stop` field). All 50 k = 0 runs are proved and
  match `eval/final/`. Every non-proved run is a resource limit: 166 memory crashes (all `oom`)
  and 2 timeouts (`near:32` of `Std.DTreeMap.Raw.Equiv.constGetEntryGED_eq/1` at N = 2,
  `random:8` of `Std.DTreeMap.Internal.Impl.Const.get!_erase!_self/10` at N = 3; both unsat
  below that N, so neither is a violation).
- **Outcomes.** 382 proved, 166 memory crash, 2 timeout. No proof is shorter than the original N
  and no proof uses a distractor. Two near sets at k = 32 have only 24 candidates (recorded as
  `k_actual`, decision 5).
- **Feasible k (decision 8).** For every goal and mode the two definitions agree (feasibility is
  monotone in k in this data). Goals by largest feasible k (0, 2, 4, 8, 16, 32):
  random 2, 2, 11, 7, 15, 13 (median 16); near 4, 5, 5, 11, 11, 14 (median 12). By bucket the
  median is 32, 16, 8 and 4 for original N 1, 2, 3–4 and 5+ in both modes. Median clause growth over
  k = 0 is about 3–4× at k = 2 and about 500× at k = 32. The smallest crashed run has 10.4 M clauses
  at the original N and the largest proved run 12.4 M, so the 2.5 GB cap sits at about 10–12 M
  clauses. These are facts only; the reading against EVAL_PLAN §7 is 7d-2's.
- **EVAL.md.** R6 is written by `eval/report.py` from `eval/specs_scaling.jsonl` and
  `eval/scaling_full/`. Regenerated twice, byte-identical, and identical under `PYTHONHASHSEED` 1
  and 777 (md5 `53e3f1036031`). The only other change to EVAL.md is R6.
- **Regression (end of the full 4.2 run):** no Lean, encoder, decoder or harness code changed since
  `814c522`, whose regression line is above (`Test/run_all.sh` exit 0, named cases 36/36); only
  `eval/report.py` (R6) changed. EVAL.md regenerates byte-identically.

### 7d-2: reading, summary, R2 breakdown, E5, E6 (EVAL_PLAN §10.10; 24 November 2026)

Same machine as 7c (Intel i7-10510U, 7,735 MiB, kernel 7.3.5-arch1-1, `vm.overcommit_memory = 1`).
§10.10 and the new status line were added to EVAL_PLAN.md first (`b050237`). Only the status
sentence in bold was replaced; the rest of that paragraph is unchanged.

- **Checks before 7d-2.** `git pull` on `eval-m7`: already up to date with `origin/eval-m7` (`e11e197`).
  Rebuilt. `Test/run_all.sh` exit 0 (M0 902/902, M1 19/19, M4 4/4, M5 10/10, `countOnly` 22/22; M2, M3, M4Lean, M5Lean and M7Lean pass; `eval/d2_check/run_all.log`). The 36 named cases (`eval/d2_check/named`) equal `eval/fix_check3/named` in outcome, N and skeleton, 36/36.
- **Decision 1.** `eval/scaling_goals.jsonl` gives 35 goals with `c:Eq` in S (19 with S = {`c:Eq`}).
  A dated correction is under the original line in "7c: synthetic scaling and the 4.2 pilot"; the
  original line is kept. The 31 matches no field of the file (for example, 32 goals have a near
  pool ≥ 24,906, and 25 of the 35 are Tier B). It entered no computation.
- **Decision 4 (R2 breakdown), in EVAL.md "R2: what blocks reason 2".** Equal to the owner's preview in
  every number: goals A 1,823 / B 1,617; "clause variable applied to arguments" A 1,591 / B 1,395;
  "clause variable as head symbol" A 1,377 / B 819; Tier B `congrArg` 1,224, `congrFun'` 480,
  `propext` 398, `congr` 266, `of_eq_true` 243; Tier A `congrArg` 1,345, `of_eq_true` 871,
  `congrFun'` 777; one blocking constant A 449 (`congrArg` 112) / B 582 (`congrArg` 294, `propext` 86).
  Reason 2 is exactly the population "accepted, not proved, some `H_main` constant rejected" (checked:
  the same 1,823 and 1,617 keys either way).
- **Decision 5 (R6 additions).** Per-goal exponent log(c₃₂ / c₈) / log 4 at the original N, from
  `countOnly` sizes. Medians equal the preview: 1.87 random, 1.73 near; with `c:Eq` 1.98 / 1.62 (35
  goals), without 1.40 / 2.08 (15). *Decision:* k is nominal. With `k_actual` (two near sets have 24)
  the near median is 1.77; EVAL.md states both. R6's main table and the feasible-k table are split by
  `c:Eq`.
- **Decision 6 (E5).** Order kept: the table `eval/m8_families.json` (md5 `24b74f9310c1`) was committed
  (`98636b6`) before any E5 count. Then the structural facts were committed (`73e46ad`):
  `Test/M8Facts.lean` (read-only; `lake env lean --run`, under the cap, peak 2,258 MB, 11 s) gives
  `eval/m8_obstacles.jsonl` (md5 `d9cea64c7c95`; 1,404 constants: 180 matchers, 17 recursors, 44
  auxiliary recursors, 1,163 other, 0 missing).
  - *Facts, not names.* About 200 of the 248 elimination constants are matchers (`…match_1`,
    `….splitter`), so the family of a matcher is read from its discriminants' types (head, or head
    after `whnf`, when it is an inductive type). Recursors and `casesOn` go by their inductive type.
    To write the table I looked at the list of distinct obstacle names, but not at any count.
  - *Table judgments* (listed in the file): Eq's own `casesOn`, `recOn`, `substr`; `of_eq_false`,
    `eq_false'`, `eq_true'`; connective congruence lemmas plus `ite_congr`, `dite_congr`; and every
    `congr_simp` lemma are 3A. `Not.elim`, `And.elim` and `Iff.elim` are family 1. Eq is the only
    inductive type whose eliminators are 3A. Induction principles that are not recursors are found
    by name (`induct|recon|caseson|cases_on|rec_on`).
  - *Result.* Obstacles all in 3A: **Tier B 946, Tier A 522** (preview 925 and 504). All in 1: B 0, A 4.
    All in 2: B 12, A 53. No out-of-reach obstacle: B 991, A 722. No obstacle at all: B 201, A 695.
  - *Difference from the preview* (computed after the counts, only to explain them): my additions
    move 15 goals per tier into "all 3A" (`ite_congr` B 10 / A 4, `Eq.casesOn` 2 / 7,
    `GetElem.getElem.congr_simp` 1 / 3, `Eq.substr` 2 / 1). With §10.10's list only (plus connective
    congruence) the counts are B 931, A 507. The remaining 6 and 3 are detail-level differences between
    the two tables, which I cannot see without the preview's table.
  - *Known gap, not changed after counting:* `Nat.casesAuxOn` (23 Tier A goals) and `Nat.recAux` (21)
    are case analysis and induction on `Nat` but escape the name rule, so the table puts them out of
    reach. As family 2 they would change the single-family counts by one goal (Tier A "all in 2" 54).
- **Decision 7 (E6).** `eval_scaling` gained a sixth configuration, `no_typing` (`staticTyping` and
  `candidatePruning` off). The harness changed; the encoder did not. `Test/eval_scaling_e6.py` counted
  the 60 cells with `countOnly`, each in its own capped process, from a clean tree at `4a03ef1`, into
  `eval/scaling_synthetic_e6.jsonl` (md5 `30411a68b7ce`, header fields as the grid's). 60/60 ok, none
  near the cap (peak ≤ 499 MB), 7.5 min of counting in all. The pre-registered grid file is untouched.
  - **T2:** both off gives 7.2–10.1× the clauses of *all* at k = 32. Either filter alone gives exactly
    the count of both. The exponent with both off is 1.78–1.81, against 1.15–1.35, so T2's low exponent
    is typing, and either filter suffices.
  - **S and T3:** static typing alone removes 2–3%, candidate pruning alone almost nothing. **T1:**
    candidate pruning or static typing alone gives *all*; both off adds 0.1–0.3%.
  - One phrase of §10.10 ("typing acts only in T2") is inexact. Static typing also acts in S and T3, by
    2–3%, and the pre-registered grid already shows it (*no_static* is above *all* there, R5). What
    holds is that T2 is the only family where it matters much.
- **Decisions 2, 3 and 8.** `eval/report.py` now writes, from the data files alone: "Summary: answers to
  Q1–Q4" at the top; "Reading the results (EVAL_PLAN §7)", one subsection per rule with its condition,
  numbers and a "Holds?" line, then "Where the rules point different ways"; and "Threats to validity".
  It does not recommend.
  - *Main-run crash share:* 1,297 of 6,000 main-run goals (21.6%). §10.10 says 21.5%, which is
    1,356 of all 6,300 runs, R1b included. EVAL.md gives both.
- **EVAL.md determinism.** Regenerated twice, then under `PYTHONHASHSEED` 1 and 777: all four byte-identical (md5 `5cc0ca775729`). Against 7c's EVAL.md, the only lines removed are the title, the introduction and R5's k = 32 table, which gains the E6 column. Everything else is added.
- **Regression (end of 7d-2):** `Test/run_all.sh` exit 0 and named cases 36/36 at the start of 7d-2 (above). No compiler, encoder or decoder code changed in 7d-2. Lean changes: the read-only `Test/M8Facts.lean` and `eval_scaling`'s extra `no_typing` configuration. Nothing was rerun except the 60 E6 counts. EVAL.md regenerates byte-identically from the data files.

### Milestone 7: summary

**What was built.**
- *Corpus (7a):* 3,000 Tier A theorem statements and 3,000 Tier B goals inside proofs from Lean core and
  `Std`, with oracle H (`H_main`, and `H_full` for R1b) by §2.3, §10.2 and §10.4. Deterministic
  (`eval_corpus`), with md5 sums in CLAUDE.md.
- *Coverage harness (7b):* `eval_run` shards under a 2.5 GB cgroup cap, driven by
  `Test/eval_driver.py` (lock, resume, crash records, `PR_SET_PDEATHSIG`). It runs the N loop to 10 and
  the baselines (`solve_by_elim` like-for-like and default, `exact?`, `apply?`). The full run is in
  `eval/full/`, and merged with the 10.7 rerun in `eval/final/`.
- *Annotations and reviews (7d-1):* exact numeral rule (`eval/corpus_numerals.jsonl`), recomputed
  compiler acceptance (`eval/corpus_hcompile.jsonl`), and seeded hand reviews (`eval/reviews/`).
- *Scaling (7c):* `countOnly` (the only encoder change of milestone 7, with its test). The synthetic
  grid (`Test/Synth.lean`, `eval_scaling`, 300 cells + full-encode check) and the 4.2 run with real
  distractors (550 runs + sizes).
- *7d-2:* the reading, the summary and the threats in EVAL.md; R2's breakdown; E5 (`Test/M8Facts.lean`,
  `eval/m8_families.json`); and E6 (`no_typing`, 60 cells).
- `EVAL.md` is generated by `eval/report.py` from the data files alone.

**What was found.**
- *Three bugs, all found by the evaluation and fixed with tests* (`Test/M7Lean.lean`):
  1. Decoder, `List.getLast_eq_head_reverse` (7b): head unification assigned a premise
     metavariable before its child was replayed (a premise mentioned in a head). Premise
     metavariables are now synthetic opaque.
  2. Decoder, `Nat.pred_eq_self_iff` (7b): the decoder used its caller's unifier configuration. It now
     sets `foApprox`/`ctxApprox` itself, as the elaborator does.
  3. Compiler, type templates (7d-1, §10.7): templates were built from the raw inferred type, without
     SPEC 4.1's preprocessing. It was a completeness bug, found by an E1 review. The 1,028 goals whose
     forest changed were rerun and merged.
- *Coverage:* `solve_by_sat` proves 836 of 3,000 Tier B goals (27.9%) and 140 of 3,000 Tier A goals
  (4.7%) with oracle H at N ≤ 10. When the goal and all of `H_main` compile, it proves 75.4% of Tier B
  goals. Proofs are small (median N 1 in Tier B). The main obstacle is higher-order constants of
  elaborated `simp` proofs (`congrArg` in 75.7% of Tier B's reason 2 goals). E5 bounds a rewriting
  extension (3A) at 946 more Tier B goals.
- *Baselines:* like-for-like `solve_by_elim` finds 96.3% of `solve_by_sat`'s Tier B proofs. On goals both close,
  the median time ratio is about 80 (1 ms against 84 ms). It also closes 1,264 Tier B goals that `solve_by_sat` does not prove, mostly by
  definitional unfolding.
- *Scaling:* SPEC 7.3's growth of about k² holds on typed problems (exponents 1.8–1.9) except T2. In T2
  either typing filter brings the exponent to 1.15–1.35 (E6). With real distractors, the median largest
  feasible k is 16 (random) and 12 (near), falling from 32 at N = 1 to 4 at N ≥ 5. The limit is always
  memory (about 10–12 M clauses under 2.5 GB).

**Open questions for the owner.**
1. Scope or scale (§10.11). The reading: rule 1 holds in part (dominance yes, Tier B's 27.9% against
   about 20% no), rule 2's R6 condition holds, rule 3 does not, rule 4 holds for Tier B.
2. If scope: does a rewriting extension (3A) handle `congrArg` chains within N ≤ 10? E5 is an upper
   bound only, and elaborated `simp` proofs may overstate the need.
3. Instances and definitional unfolding are behind most unexplained failures and R7's reviews, and
   behind most E1 goals. They are outside SPEC §2 and outside every milestone 8 family.
4. The R6 sample is all proved goals, by proved N, with near close to random for 35 of 50. Is a second
   scaling measurement needed, for example with a premise selector?
5. Before SPEC.md takes in the results: the two decoder fixes and the type-template fix (§10.10, "Order").
- **Regression (end of milestone 7, the 7d acceptance criterion):** EVAL.md regenerates from the JSONL and JSON
  files alone, byte-identically (md5 `5cc0ca775729`). NOTES.md has the Milestone 7 sections. `Test/run_all.sh` exit 0
  and named cases 36/36 equal to `eval/fix_check3/named` on the final code; the library (`SolveBySat/`) last
  changed at `49cd3c6` (`countOnly`, the only encoder addition of milestone 7).

### End of milestone 7: spec, archive tag and merge (EVAL_PLAN §10.11; 24 November 2026)

- **Plan.** §10.11 and the new status line were added to EVAL_PLAN.md on `eval-m7` (`7cdbc80`).
- **Spec.** The owner's revised `SPEC.md` was on `origin/main` (`1a838be`), not in this working tree,
  so it was copied from there. md5 `5cb69d2d6d34…`, as required. Committed on `eval-m7` ("SPEC.md: fold
  in milestone 7", `fc61dd9`); `SPEC(out of date).md` and `SPEC.pdf` were left as they were on `eval-m7`.
- **Archive tag.** `m7-data` (annotated: "Milestone 7 evaluation data, archived; EVAL.md regenerates
  here") on `fc61dd9`, the head of `eval-m7`, pushed. Nothing more is committed to `eval-m7`.
  - *Check:* in a worktree of `m7-data`, `python3 eval/report.py` rewrites EVAL.md byte-identically (md5
    `5cc0ca775729`), following the recipe of `eval/README.md`.
- **Merge.** Branch `m7-merge` from `origin/main` (`43f6712`), `git merge --no-ff --no-commit m7-data`.
  - *Conflict:* `EVAL_PLAN.md` only (add/add with the early upload `14e094d`); `eval-m7`'s version taken.
  - *`main`'s own deletions kept.* `main` had deleted `SPEC(out of date).md` (`f4291b1`) and `SPEC.pdf`
    (`43f6712`) on 24 November. `eval-m7` never changed either file after the merge base, so the true
    merge keeps the deletions, and both files remain on `m7-data`. I read "Keep, outside `eval/`:
    everything" as "remove nothing from `eval-m7`'s side", not as undoing the owner's deletions on `main`.
  - *Kept in `eval/`:* `report.py`, `merge.py`, `reviews/` (18 files), and the new `README.md`.
    `.gitignore` already had `__pycache__/`.
  - *Removed from the merged tree* (they stay on `m7-data`): 351 files, 70.9 MB.

| path | files | size |
| --- | --- | --- |
| `eval/c7_check/` | 17 | 157.8 kB |
| `eval/calib/` | 19 | 423.8 kB |
| `eval/corpus_A.jsonl` | 1 | 4.7 MB |
| `eval/corpus_B.jsonl` | 1 | 3.9 MB |
| `eval/corpus_hcompile.jsonl` | 1 | 2.5 MB |
| `eval/corpus_numerals.jsonl` | 1 | 2.1 MB |
| `eval/corpus_stats.txt` | 1 | 1.1 kB |
| `eval/d2_check/` | 7 | 65.1 kB |
| `eval/final/` | 2 | 11.0 MB |
| `eval/fix_check/` | 16 | 269.7 kB |
| `eval/fix_check2/` | 28 | 894.0 kB |
| `eval/fix_check3/` | 7 | 62.0 kB |
| `eval/forests/` | 4 | 10.4 MB |
| `eval/full/` | 79 | 17.2 MB |
| `eval/m8_families.json` | 1 | 4.2 kB |
| `eval/m8_obstacles.jsonl` | 1 | 122.9 kB |
| `eval/merge_check/` | 7 | 62.0 kB |
| `eval/pilot/` | 7 | 255.4 kB |
| `eval/pilot_driver.log` | 1 | 0.7 kB |
| `eval/pilot_driver_part1.log` | 1 | 1.5 kB |
| `eval/rerun/` | 28 | 2.5 MB |
| `eval/rerun_check/` | 19 | 310.6 kB |
| `eval/scaling_full/` | 17 | 1.8 MB |
| `eval/scaling_full_driver.log` | 1 | 13.0 kB |
| `eval/scaling_full_run.sh` | 1 | 0.6 kB |
| `eval/scaling_goals.jsonl` | 1 | 133.0 kB |
| `eval/scaling_pilot/` | 7 | 152.0 kB |
| `eval/scaling_pilot_driver.log` | 1 | 0.4 kB |
| `eval/scaling_pool.jsonl` | 1 | 2.3 MB |
| `eval/scaling_pool_all.jsonl` | 1 | 5.2 MB |
| `eval/scaling_synthetic.fullcheck.jsonl` | 1 | 38.5 kB |
| `eval/scaling_synthetic.jsonl` | 1 | 210.1 kB |
| `eval/scaling_synthetic_e6.jsonl` | 1 | 43.9 kB |
| `eval/specs_full.jsonl` | 1 | 2.3 MB |
| `eval/specs_named.jsonl` | 1 | 5.6 kB |
| `eval/specs_pilot.jsonl` | 1 | 44.2 kB |
| `eval/specs_rerun.jsonl` | 1 | 483.2 kB |
| `eval/specs_scaling.jsonl` | 1 | 681.2 kB |
| `eval/specs_scaling_pilot.jsonl` | 1 | 51.6 kB |
| `eval/test_runs/` | 62 | 66.0 kB |
| `eval/tmplscan_7d1.jsonl` | 1 | 541.2 kB |
| total | 351 | 70.9 MB |

  - CLAUDE.md now describes `main`: the layout, the data on `m7-data`, the machine checks that need the
    archive, and that milestone 7 is done.
  - *Not rerun here:* the 36 named cases need `eval/specs_named.jsonl` and `eval/fix_check3/named`, which
    are on `m7-data` only. They were last run at 7d-2, 36/36 (`eval/d2_check/named` on `m7-data`), and no
    Lean code has changed since.
- **Regression (end of milestone 7, the merge):** on the merged tree (before the merge commit), `lake build` and `Test/run_all.sh` exit 0 (M0 902/902, M1 19/19, M4 4/4, M5 10/10, `countOnly` 22/22; M2, M3, M4Lean, M5Lean and M7Lean pass). The Lean code is `m7-data`'s, unchanged. The named cases are not rerun here (above); EVAL.md regenerates byte-identically on `m7-data`.

## Milestone 8: scale, with a rewriting probe first (M8_PLAN.md)

### 8a: probe set-up and pilot (M8_PLAN §2; 24 November 2026)

Branch `m8`, made from `main` after the milestone 7 merge (`2f211b1`). Same machine as milestone 7
(Intel i7-10510U, 7,735 MiB, kernel 7.3.5-arch1-1, `vm.overcommit_memory = 1`). `M8_PLAN.md` was
added as written (`8221ac6`).

#### Inputs (§2.8), extracted before any run

`python3 Test/m8a_setup.py inputs ../m7-data` reads a worktree of tag `m7-data` (`fc61dd9`). It computes
the E5 population with `m7-data`'s own `eval/report.py`: accepted, not proved in `eval/final/`, every
obstacle in family 3A. The result is **522 Tier A and 946 Tier B**, as in EVAL.md E5. Then it copies the
records of those 1,468 goals and of the 50 control goals into `eval/m8a/inputs/` (`MD5SUMS` there):

| file | md5 | what |
| --- | --- | --- |
| `corpus.jsonl` | `4c2c2e270f3d` | corpus records (`corpus_A/B.jsonl`) of the 1,518 goals |
| `hcompile.jsonl` | `c6d4fbd1ca76` | compiler verdicts (`corpus_hcompile.jsonl`) |
| `final.jsonl` | `eb2d223580c8` | final results (`eval/final/results.jsonl`) |
| `specs_full.jsonl` | `13d80428543a` | milestone 7's specs of the same goals (*addition*: H in run order, `thm`, `pos`, `nctx`) |
| `population.jsonl` | `69230cf475e1` | the E5 population: key, tier, obstacles and their families (*addition*) |
| `m8_families.json` | `24b74f9310c1` | the E5 table, as committed in 7d-2 |
| `m8_obstacles.jsonl` | `d9cea64c7c95` | the E5 facts, as committed in 7d-2 |
| `scaling_goals.jsonl` | `99041d07b319` | the 50 scaling goals, as committed in 7c |

The two additions are derived from the same `m7-data` files. They let the sample and the specs be rebuilt
from `eval/m8a/inputs/` alone.

#### Sample (§2.2), drawn before any run

`python3 Test/m8a_setup.py sample` writes `eval/m8a/goals.jsonl`, using the hash rule of NOTES.md 7c with
seed 80101: SHA-256 of `"80101:<key>"`, ascending, first 100 Tier B and 50 Tier A keys of the population.
- *Decision (the plan does not rank the controls):* the 50 control goals are ranked by the same rule and
  seed. §2.6's "5 highest-ranked control goals" are their first five.
- Each record has the rank, the H_main of milestone 7's spec in run order, and the accepted H_main
  (`hcompile`'s `accepted`, in that order). For the controls, the accepted H_main equals
  `scaling_goals.jsonl`'s (checked).

| group | goals | \|H_main\| median / p90 / max | accepted \|H_main\| median | milestone 7 outcome |
| --- | --- | --- | --- | --- |
| rewriting, Tier B | 100 | 4 / 9 / 11 | 2 | no proof ≤ 10: 82, memory crash: 18 |
| rewriting, Tier A | 50 | 8 / 12 / 17 | 5 | no proof ≤ 10: 28, memory crash: 22 |
| control | 50 | 1 / 8 / 11 | 1 | proved: 50 (original N 1: 12, 2: 12, 3: 10, 4: 3, 5: 6, 6: 4, 7: 1, 8: 2) |

#### The rules (§2.3): `Test/M8Rules.lean` (harness only; `SolveBySat/` unchanged)

- *Symbols.* The constants of the goal's statement and of its accepted H_main constants' statements, both
  preprocessed with `SolveBySat.preprocess` (SPEC 4.1). *Decision:* the H constants' statements are
  preprocessed too, for consistency with the goal.
- *Predicate and function symbols.* A predicate symbol's type ends in `Prop`, and a function symbol's
  type ends in a type that is not a sort. Type formers and proofs get no rules. Positions are the
  binders of the symbol's type, without reduction, numbered from 0.
- *Eligible positions* as §2.3 says. A `Prop` position uses `↔`. Proofs:
  `congrArg (fun y => f … y …) h`, `Eq.mpr (congrArg (fun y => P … y …) h) hp`, and `propext h` for `↔`.
  They are built with `mkAppM ``congrArg`, not `Meta.mkCongrArg`, which rewrites special cases.
- *Names.* `_probe.<symbol>.<kind>.«<i>»`, where kind is `congr`, `subst`, `congr_iff` or `subst_iff`.
  **Deviation:** `<i>` is a *string* component. A numeric component is read back as a hygiene macro
  scope when the name goes through syntax, and the test tactic could not name the rule ("Unknown
  constant `_probe.Eq.subst✝`").
- *H* is the accepted H_main constants, then `Eq.refl`, `Eq.symm`, `Eq.trans` if absent, then the rules
  sorted by `Name.toString`. In the shard, each goal's rules are added to a fresh copy of the base
  environment.
- *Harness (`Test/EvalRun.lean`).* New optional spec fields `probe` and `probe_group`; specs without them
  run as before. A probe run watches every H constant outside H_main (`probe_extra_used`, `uses_rule`)
  and records the rule counts and failures. It also applies the stop rules of §2.5:
  - a control uses the 4.2 monotonicity rule. 4.2's k = 0 rule (same N as `eval/final/`) is *not*
    applied to probe specs, because rules may legitimately shorten a proof;
  - a rewriting goal proved with H_main constants only stops the run (exit 6).

  `eval_run sizes` builds the same H. The new `eval_run probe-rules` subcommand writes the rule
  bookkeeping without solving anything.
- **Hand examples (`Test/M8Probe.lean`, now in `Test/run_all.sh`).** A test-only tactic,
  `solve_by_sat_probe`, generates the rules for the goal and calls the unchanged `solve_by_sat`. It drops
  compiler-rejected constants first, as the harness does. Inside a proof, Lean 4.36 accepts new
  declarations only under the current theorem's prefix, so the file sets `Elab.async false`.
  - P1, `a = b → f a = f b`: proved at N = 2 (`_probe.f.congr.«0» a b h`); none at 1.
  - P2, `h : x = y ⊢ P (f x) → P (f y)`: proved at N = 5,
    `_probe.P.subst.«0» (f y) (f x) (_probe.f.congr.«0» y x (Eq.symm h)) hp`; none at 4.
  - **P3, P4: a `Prop` position with `↔` cannot be proved as M8_PLAN §2.3 is written.** The rules build
    and the kernel accepts them (`_probe.Q.subst_iff.«0» : ∀ (a b : Prop), (a ↔ b) → Q b → Q a`). But
    the unchanged compiler rejects every `↔` rule: the premise `a ↔ b` over Prop variables compiles to
    clauses whose head is a clause variable (SPEC §2). The test records this outcome with `#guard_msgs`.
    As §2.3 says for rejected rules, the `↔` rules are kept in the generator and recorded, and the probe
    runs as written. Alternatives are proposed to the owner, not adopted.
- **No rules, no change.** The 36 named cases through the probe harness (`eval/m8a/named_check`, specs
  read from `m7-data`) equal `m7-data`'s `eval/fix_check3/named` in outcome, N and skeleton: 36/36.
- **Rules over the 200 goals** (`eval/m8a/rules.jsonl`, `eval_run probe-rules`, 15 s, peak 742 MB):

  | group | rules: median / p90 / max | accepted by the compiler: median / p90 / max |
  | --- | --- | --- |
  | rewriting, Tier B | 9 / 16 / 29 | 8 / 15 / 29 |
  | rewriting, Tier A | 11 / 18 / 25 | 9.5 / 17 / 23 |
  | control | 8 / 11 / 14 | 6 / 10 / 14 |

  - Built: 1,092 `congr`, 699 `subst`, 162 `subst_iff`, 0 `congr_iff`.
  - **Failed to build: 116.** In every one, the symbol's *result type* depends on the rewritten argument
    (`OfNat Nat y` 63, `Decidable (y < m)` and its variants 22, `BitVec y` 4, `y.Pos`, …), so the
    `congrArg` motive is ill-typed. §2.3 excludes positions that *another argument's* type depends on, but
    not ones the result type depends on, so these are built, fail and are recorded, as §2.3 says.
  - **Rejected by the compiler: 184.** All 162 `subst_iff` rules (`And`, `Or`, `Iff`: the `↔` premise, as
    in P3), plus 22 whose clause variable is applied to arguments (higher order).
  - No H_main constant is rejected.

#### Pilot (§2.6): `eval/m8a/pilot/`

`python3 Test/m8a_run.py run eval/m8a/specs_pilot.jsonl eval/m8a/pilot`, from a clean tree at `9329aca`.
It runs the driver with milestone 7's limits, then the `countOnly` sizes. Runs took 791 s; sizes, 38 counts
(N = 5 and the last N), took 400 s. Driver exit 0. **No stop rule fired.**
- *Sizes for the controls (addition):* a control's original N is also counted, for §2.7's comparison with
  milestone 7. The crashed control stopped at N = 4, below its original N of 6.
- *Pilot bookkeeping:* the sizes pass was run a second time, from scratch, after `m8a_run.py` was fixed
  (rule counts for crash records from `rules.jsonl`, crash times from the driver's `elapsed_s`, timing
  accumulated over passes). The runs were not repeated. Their time (791 s) is the driver's own record.
- `eval/m8a/pilot_summary.md` has every pilot run (`python3 Test/m8a_run.py summary eval/m8a/pilot`).

| group | runs | proved | memory crash | proved with a rule |
| --- | --- | --- | --- | --- |
| rewriting, Tier B | 10 | 1 (N = 2) | 9 | 1 |
| rewriting, Tier A | 5 | 0 | 5 | – |
| control | 5 | 4 (each at its original N) | 1 | 0 |

- The rewriting proof: `B/Int.ediv_gcd_ne_zero_of_ne_zero_right/5` at N = 2,
  `_probe.Nat.cast.congr.«2»(Int.gcd_comm)`. Milestone 7 found no proof ≤ 10.
- **Every crash is the 2.5 GB cap,** at last N 3–10, with 9.7–26 M clauses at the last N. Groundness plus
  decomposition is 95–99% of them. Where milestone 7 has a CNF at the same N, the rules multiply it
  2.3–17× (0.87 M → 15.0 M at N = 6; 5.16 M → 11.8 M at N = 10).
- **Controls, clauses at the original N:** 1,079 → 42,094 (39×), 3,234 → 39,282 (12×),
  246,708 → 2,981,513 (12×), 1,284,012 → 2,489,298 (1.9×). One control, proved at N = 6 in milestone 7
  with 8.05 M clauses, has 28.9 M with the rules and crashed at N = 4: the rules made it infeasible.
  That is a resource limit, which §2.5 allows.
- **Projection for the 200 runs: 3.3 h** (runs and sizes; rewriting Tier B 1.8 h, Tier A 1.2 h, control
  0.4 h). That is well under about 24 h, so no reduction is proposed. The full run waits for the owner's
  approval.
#### Open decisions for the owner (before the full 8a run)

1. **Approve the full run (§2.6).** 200 runs (100 Tier B and 50 Tier A rewriting goals, 50 controls) with
   the pre-registered limits; the pilot's projection is 3.3 h, so no reduction is proposed. The full run
   repeats the 20 pilot specs, as 4.2 did, unless the owner prefers to keep the pilot's results and run
   only the other 180.
2. **The `↔` rules (§2.3).** The unchanged compiler rejects every `↔` rule (P3, P4 above; all 162
   `subst_iff` rules over the 200 goals), so Prop positions get no usable rule. Options:
   - **(a) keep §2.3 as written** (recommended): the `↔` rules stay in the generator, are recorded as
     rejected, and the report states that rewriting at a Prop position is outside the class of the
     unchanged tactic;
   - **(b) `=` between Props** in place of `↔`: likely accepted, but of little use, because the only
     source of such equalities is `propext`, which the compiler also rejects;
   - **(c) instantiate the `↔` rules** at the Prop subterms of the goal and H, so that no Prop variable is a
     head: closest to the plan's intent, but the rules are then no longer universally quantified (§2.3),
     and it is an amendment to record in M8_PLAN §4.
3. **Decisions taken here that the owner may overrule** (each recorded above):
   - the controls are ranked by the same hash rule and seed as the rewriting goals (the plan gives no
     ranking for them);
   - rule indices are string name components (`«0»`), not numeric ones;
   - 4.2's k = 0 stop rule (same N as `eval/final/`) does not apply to probe controls, because rules may
     shorten a proof; the monotonicity rule does apply;
   - each control is also sized at its original N, in addition to N = 5 and its last N;
   - rules whose result type depends on the rewritten argument are attempted, fail to build (116) and are
     recorded, since §2.3 excludes only positions on which another *argument's* type depends;
   - on `main`, the owner's deletions of `SPEC(out of date).md` and `SPEC.pdf` were kept in the merge (both
     files remain on `m7-data`).
4. **What the pilot already suggests** (facts for 8b, not a decision): with the rules, 14 of 15 rewriting
   goals and 1 of 5 controls exceed the 2.5 GB cap before N = 10, with groundness plus decomposition at
   95–99% of the clauses. The full run will likely measure mostly where memory runs out, as §10.11
   anticipated.

- **Regression (end of the 8a set-up and pilot):** `Test/run_all.sh` exit 0 on `m8` at `52e4f79`, with
  `Test/M8Probe.lean` added (M0 902/902, M1 19/19, M4 4/4, M5 10/10, `countOnly` 22/22; M2, M3, M4Lean,
  M5Lean, M7Lean and M8Probe pass; `eval/m8a/run_all.log`). The named cases are 36/36 with the probe
  harness and no rules. `SolveBySat/` is unchanged since milestone 7. After `52e4f79` only Python files
  (`Test/m8a_run.py`) and data changed.

### 8a: the full run (M8_PLAN §2.4–2.6, amendment 4.1; 24 November 2026)

#### Before the run

- **Plan.** Amendment 4.1 and the new status line were added to M8_PLAN.md as written (`cbce65e`).
- **Machine checks.** `vm.overcommit_memory` = 1. The user session delegates the memory controller,
  and `systemd-run --user --scope -p MemoryMax=200M` killed a 400 MB allocation (exit 137). 6.6 GB was
  available outside the slice. `Test/run_all.sh` exit 0 before the change (`eval/m8a/run_all_before_4.1.log`).
- **Rules (decisions 1–3), `Test/M8Rules.lean`.** `SolveBySat/` is unchanged.
  - A `Prop` position takes `a = b`, like every other position. The `_iff` rules are gone.
  - A position the symbol's result type depends on is skipped and counted (`probe_skipped_dep`).
  - `propext` equations: for each accepted H_main constant, the split paths of SPEC 4.2 are walked
    without reduction. `∧` gives `l` and `r`; `↔` gives `mp` (extra premise: the left side) and `mpr`
    (extra premise: the right side); a `∀` component adds binders, at most 6 steps deep. Every path whose
    head is `L ↔ R` gives `_probe.<c>.propext.«<path>»` (`root`, or the steps joined by `_`). It has the
    same binders and premises, head `L = R`, and is proved by `propext` of the projected proof. Each one
    is kernel-checked by `addDecl`.
  - The shard records `uses_propext`. The pilot's bookkeeping is kept as `eval/m8a/rules_pilot.jsonl`.
- **Rules over the 200 goals** (`eval/m8a/rules.jsonl`, `eval_run probe-rules`, 15 s):
  - built: 1,092 `congr`, 861 `subst` (699 before, plus the 162 Prop positions now on `=`), 79 `propext`
    (77 at the root, 2 on an `mp` path);
  - failed to build: 0 (pilot 116); positions skipped because the result type depends on them: **116**,
    the pilot's 116 failures;
  - rejected by the compiler: 184, as in the pilot, but different rules. 162 are `subst` rules at a Prop
    position of a *connective* (`Iff` 134, `And` 22, `Or` 6): the connective's head splits (SPEC 4.2) into
    the variable heads `a`, `b`. The other 22 have a clause variable applied to arguments. No `propext`
    equation is rejected.

  | group | rules: median / p90 / max (pilot) | accepted (pilot) | goals with a `propext` equation |
  | --- | --- | --- | --- |
  | rewriting, Tier B | 10 / 17 / 29 (9 / 16 / 29) | 9 / 15 / 29 (8 / 15 / 29) | 28 |
  | rewriting, Tier A | 11 / 19 / 26 (11 / 18 / 25) | 10 / 17 / 24 (9.5 / 17 / 23) | 15 |
  | control | 8 / 12 / 15 (8 / 11 / 14) | 7 / 11 / 14 (6 / 10 / 14) | 13 |

  **All 38 sampled rewriting goals with a `propext` obstacle get at least one `propext` equation,** and
  so do all 9 whose only obstacle is `propext`. 56 of the 200 goals get one.
- **Hand examples (decision 5), `Test/M8Probe.lean`.** P3 and P4 are replaced, and P5 is added, each with
  its minimality check:
  - P3, `(¬ a ≤ b) = (b < a)` from `Nat.not_le`: 1 node, `_probe.Nat.not_le.propext.root`. With N = 1
    there is no smaller N to check; the test pins the equation's statement instead.
  - P4, `Q (¬ a ≤ b) → Q (b < a)`: **proved** at 4 nodes,
    `_probe.Q.subst.«0» (b < a) (a ≤ b → False) (Eq.symm _probe.Nat.not_le.propext.root) h`, through a
    substitution rule at a Prop position. There is no proof at 3. The probe tactic also logs that
    `Iff`'s own substitution rules are rejected, as above; the minimality check matches errors only
    (`#guard_msgs (error, drop info)`).
  - P5, `A ∧ B` from `hA`, `h : B ↔ C`, `hC`, with no rules: 4 nodes, `⟨hA, h.mpr hC⟩`; none at 3.
- **No rules, no change.** The 36 named cases through the amended harness (`eval/m8a/named_check_4.1`)
  equal `m7-data`'s `eval/fix_check3/named` in outcome, N and skeleton: 36/36.
- **Acceptance with the amended rules.** `Test/run_all.sh` exit 0 (M0 902/902, M1 19/19, M4 4/4, M5 10/10,
  `countOnly` 22/22; M2, M3, M4Lean, M5Lean, M7Lean and M8Probe pass; `eval/m8a/run_all_4.1.log`).
- **Specs (decision 4).** `eval/m8a/specs.jsonl` was regenerated. The specs do not hold rules, because the
  shard generates them, so each spec now records `"probe_rules": "amendment 4.1"`; the shard does not read
  that field. md5 `86c57c212a83`. `specs_pilot.jsonl` (`529796ddec3a`) is the pilot's record and is no
  longer rewritten. The full run repeats the 20 pilot specs.
- **Detached run.** `Test/m8a_full.sh`, started with `setsid nohup`, runs `Test/m8a_run.py run` (the driver,
  then the sizes). The after-shard hook is `Test/m8a_publish.sh`: it writes `eval/m8a/full/STATUS.md`,
  commits `eval/m8a/full/` only, and pushes `m8`. The 7b scripts push `eval-m7`, which is now an archive,
  so they are not used.

#### The run (`eval/m8a/full/`)

- Started detached from a clean tree at `55d25b4` (12:32). Runs finished at 14:44 (7,895 s); sizes, 378
  `countOnly` counts, at 15:40 (3,371 s, all `ok`). Total 3.1 h, against the pilot's 3.3 h projection.
  Wrapper exit 0. The hook pushed `STATUS.md` after each of the 4 shards and at the end (`2dc5ab8`).
- **Stop rules (§2.5): none fired.** No decoder failure. Every control that is not proved hit a resource
  limit. Every rewriting proof uses a constant outside H_main.
- **Report.** `eval/m8a/report.py` writes `eval/m8a/PROBE.md` from the data files alone. Regenerated twice
  and under `PYTHONHASHSEED` 1 and 777: byte-identical (md5 `44a850dbd2b1`).

| group | runs | proved | no proof ≤ N | memory crash | solver timeout |
| --- | --- | --- | --- | --- | --- |
| rewriting, Tier B | 100 | 16 | 1 | 52 | 31 |
| rewriting, Tier A | 50 | 5 | 2 | 33 | 10 |
| control | 50 | 43 | 0 | 6 | 1 |

- **Rewriting proofs:** 21 of 150 goals that milestone 7 did not prove, at N 1–8 (Tier B: N = 1 for 5 goals,
  2 for 5, 3 for 2, 4 for 3, 5 for 1). Every proof and its rules are in PROBE.md.
  - 8 Tier B proofs use a `propext` equation, all on goals with a `propext` obstacle: 8 of those 28, and
    none of the 10 such goals in Tier A (all 10 crashed).
  - 11 use a generated congruence or substitution rule (6 in Tier B, all 5 in Tier A). The other 10 are the 8
    `propext` proofs and 2 proofs that need only `Eq.refl` (surprise 2).
- **Milestone 7's answer against 8a's, rewriting goals:**
  - no proof ≤ 10 → proved 20, memory crash 46, timeout 41, no proof ≤ 10 3;
  - memory crash → memory crash 39, proved 1.
- **Size.** At N = 5 the rules multiply the clauses 17.7× (Tier B), 13.2× (Tier A) and 5.0× (controls), as a
  median over goals with a milestone 7 count. Groundness plus decomposition is 95–96%. Over crashed runs
  with a milestone 7 count at the same N, the median is 16.5× (range 2.3–258). The smallest crashed CNF has
  9.47 M clauses.
- **Controls:** 43 of 50 stay feasible. All 24 with original N ≤ 2 stay feasible, 11 of 13 at N 3–4 and 8 of
  13 at N ≥ 5. Clauses at the original N grow by a median of 13.6× (range 2.4–183). The seven that are lost
  (6 memory, 1 timeout) all had an original N of 3 or more. One control proof uses a rule
  (`A/Lean.Grind.Order.eq_trans_false'`, at its original N 4).
- **Proved share by rules:** no rewriting goal with more than 10 accepted rules is proved (0 of 56). With
  10 or fewer, 21 of 94 are.

#### Surprises

1. **The rules mostly turn definite answers into resource limits.** 87 of the 110 rewriting goals with a
   certified "no proof ≤ 10" in milestone 7 now end at a limit (46 memory, 41 solver timeout). Only 3 keep a
   certified answer. The pilot had no timeouts; the full run has 42, all at the 20 s per-call solver limit,
   at N 3–10 (mostly 6–8).
2. **Two "rewriting" goals need no rewriting.** `B/List.mkSlice_ric_eq_mkSlice_rio/0` is proved by `Eq.refl`
   alone (N = 1), and `B/Array.contains_filter/15` by an H_main lemma applied to `Eq.refl` (N = 2). E5 counted
   them as all-3A because their oracle proofs use `congrArg`/`propext`. They failed in milestone 7 only
   because `Eq.refl` was not in their H_main, which the oracle H filter (§2.3) leaves out.
3. **`propext` equations are the most effective rule.** They prove 8 of the 28 Tier B goals with a `propext`
   obstacle (29%), against 8 of the 72 without one (11%). Seven of those 8 proofs have 1 or 2 nodes.
4. **The pilot's one changed goal.** `B/Std.DTreeMap.Raw.mem_of_mem_union_of_not_mem_left/5` crashed in the
   pilot and is now proved at N = 1 by a `propext` equation, which amendment 4.1 added.
5. **Substitution at Prop positions works only for opaque predicates.** For the connectives (`Iff`, `And`,
   `Or`) the `=` substitution rules are rejected, because their heads split into variable heads (162 of the
   184 rejections). P4's `Q` works.

- **Regression (end of the full 8a run):** `Test/run_all.sh` exit 0 at `55d25b4` with the amended rules and
  P3–P5 (`eval/m8a/run_all_4.1.log`). The named cases are 36/36 with the amended harness and no rules.
  `SolveBySat/` is unchanged since `m7-data` (empty `git diff`). After `55d25b4`, only data (`eval/m8a/full/`),
  `PROBE.md`, NOTES.md and CLAUDE.md changed. PROBE.md regenerates byte-identically.

### 8b: measurements (M8_PLAN §4.2, §4.3; 24 November 2026)

- **Plan.** Sections 4.2 and 4.3 and the new status line were added to M8_PLAN.md as written (`a108c9e`).
- **Machine checks.** `vm.overcommit_memory` = 1. The memory controller is delegated, and a 400 MB allocation
  under `MemoryMax=200M` was killed (exit 137). 5.4 GB was available. `Test/run_all.sh` exit 0 before any change.

#### Diagnostics without changing the CNF (§4.3 "Rules")

- **No hooks.** `SolveBySat/` is unchanged (empty `git diff 5820197 -- SolveBySat`).
  - The diagnostics are a new module, `Test/M8Diag.lean`. It rebuilds the per-node object graph with the
    encoder's own public builders (`Encode.build`, `buildValue`, `buildGround`, `buildType`) and copies the
    encoder's candidate lists, typing decisions and pair loop.
  - It replays each grounding candidate's and each decomposition pair's clauses with the encoder's own gadgets
    (`addClause`, `eqUnder`), in a scratch counting CNF, with the encoding's real labels and `sv` literals.
    So constant folding is identical, and every clause is attributed exactly.
  - Every point checks itself: the replayed totals must equal the encoder's "8 groundness" and
    "5 decomposition" counts, and the kept candidates must equal `Encoding.sv`.
  - `eval_run` gains three subcommands: `diag` (M1–M4, with `countOnly`), `diag-models` (M5) and `dimacs`.
    `m8b_dimacs73` writes the SPEC 7.3 encodings.
- **DIMACS byte-identical** (`eval/m8b/dimacs_md5.txt`). The 36 named cases at their milestone 7 N, and the 9
  SPEC 7.3 instances with all refinements on and all off (18 encodings), were compared three ways:
  diagnostics run on the encoding first (`on`), not run (`off`), and the same tools built against
  `SolveBySat/` at `5820197` (a worktree). All 54 files are equal in all three. The 7.3 counts match SPEC 7.3
  (for example 9 lemmas, N = 12, all off: 5,159,936 clauses).
- **Hand count (`test_m8diag`, in `Test/run_all.sh`).** L1 at N = 2: 48 `sv`, all eigenvariable slots (24 at the
  same node, 12 at a smaller and 12 at a larger index), and no decomposition pair; recounts equal the
  encoder's. The test caught a bug in the first version: the copy had left out the eigenvariable candidates
  (0 `sv`, 6 kept-candidate mismatches). Fixed before any measurement.

#### M4: the bounds argument, checked against the encoding

- **Depth.**
  - `gp(0, root)` is forced, and there is at most one `gp` per node (6.1), so node 0 solves exactly the root.
  - A node β ≥ 1 has exactly one parent edge `y(α, β, k)` (6.2), and `cl(α, c) ∧ y(α, β, k) ⇒ gp(β, g_k)`
    forces it to solve the premise or data position at index k of its parent's clause. The root is no clause's
    premise, so only node 0 solves it.
  - The parent solves some g′, and applies c only if c statically matches g′ (6.4 forbids every other pairing).
    So depth(β) ≥ d(g′) + 1 ≥ d(g_k), by the fixpoint.
  - Parents have smaller indices (5.1, 6.2), so depth(β) ≤ β.
- **Size.**
  - Every premise index of the applied clause needs a child (6.2). Data indices need none (6.9), so they count 0.
    Children are distinct nodes with larger indices.
  - By induction on the subtree, the subtree at α has at least s(g) nodes (cs(c) for the clause applied), all
    with indices in [α, N). So α + s(g) ≤ N.
- **What is ignored.** The fixpoint ignores unification and the scope of local clauses (6.3). Both only add
  options, so d and s stay lower bounds.
- **Strength of the claim.** The argument uses only structural clauses, so the bounds hold in *every model of
  the CNF*, not only in decoded proofs. So a clause conditioned on an excluded `cl` or `gp` literal is
  satisfied in every model: the "dead" shares are exact.
- **No flaw was found.**
- **On models (`eval/m8b/models/`, `diag-models`).**
  - The 64 proved 8a runs (with the rules) and the 26 named cases with a proof (milestone 7's H) were
    re-solved at their proved N (solver limit 20 s), decoded and kernel-checked: 64/64 and 26/26 SAT, every
    proof valid, and every proof has exactly N nodes, so each re-solve gives a proof of the same N.
  - All 374 + 118 `gp` and `cl` pairs used pass the bounds: **0 violations**.

#### M1–M4 on the 400 points (`eval/m8b/points/`)

- `python3 Test/m8b_run.py points eval/m8b/specs_points.jsonl eval/m8b/points 5 --publish`, detached, from
  `5428a9c` (17:03 to 18:50, 6,452 s), one capped `eval_run diag` process at a time.
- **No memout and no crash:** 400/400 `ok`. **Recount checks: 800/800 sections equal the encoder; 0
  kept-candidate mismatches.**
- *Publishing.* The driver published only between diag processes, and with no memout there was only one
  process. So a separate loop (`m8b_run.py publish-loop`, every 20 minutes) pushed `STATUS.md` from 144
  points on. It was stopped by PID at the end.
- **Report.** `eval/m8b/report.py` writes `eval/m8b/DIAG.md`. Regenerated twice and under `PYTHONHASHSEED`
  1 and 777: byte-identical (md5 `97b344cade3d`).

#### Surprises

1. **M4 removes a lot.**
   - Least depth and least size exclude a third of all `gp` and `cl` pairs (33–36% with rules, 39–42%
     without).
   - The clauses that depend only on excluded pairs are **50% of all clauses with the rules and 65% without**
     (pooled; groundness 38% / 47%, decomposition 58% / 68%).
   - These clauses are satisfied in every model.
2. **Decomposition is dominated by types and universe levels, not by the goals' terms.** With the rules, the
   largest symbols are `lvl:succ/1` (32% of decomposition), `c:List/2` (20%) and `sort/1` (10%), then
   `lvl:max/2`. These are mostly type-template objects (the typing clause), and in a point the largest
   symbol alone is a median 46% of decomposition. Without rules, `c:List/2` is 45% pooled.
3. **Decomposition is 82–84% between different nodes**, and with the rules 85% is between templates in the same
   static may-equal component. So the component rule recorded in DIAG.md separates little once the rules
   connect the symbols. Without rules it is 58% pooled, but a median 99%: a few large points have big
   cross-component shares.
4. **Groundness candidates.**
   - 91% of the groundness clauses with the rules (84% without) come from rigid-position candidates.
   - The split by node index is symmetric by construction (each slot considers every node's copies):
     39 / 20 / 39% for smaller, same, larger.
   - In the models, the chosen candidates are mostly at the same node or an ancestor. An eigenvariable slot is
     never a descendant's or an unrelated node's.
   - But rigid positions are chosen at a descendant (26 of 113) and at an unrelated node (9) too, and value
     objects at a descendant (5 of 6) in the named cases.
5. **Label width W is 18–35 bits** (median 27 with rules, 25 without). `idx` and `rank` are the variable parts
   (6–13 and 3–11 bits); `esc` is N = 5.

- **Slip, recorded.** In `1115737` a `sed` replacement containing `&` mangled `Test/run_all.sh`'s build line.
  It was repaired in `5428a9c` before the suite was run with the new test. The 1.3 GB of DIMACS files written
  for the identity check were on `/tmp`, a tmpfs here, and were deleted right after the check (CLAUDE.md's
  lesson).
- **Regression (end of 8b measurements):** `Test/run_all.sh` exit 0 at `5428a9c` with `test_m8diag` (M0
  902/902, M1 19/19, M4 4/4, M5 10/10, `countOnly` 22/22, M8 diagnostics 10/10; M2, M3, M4Lean, M5Lean,
  M7Lean, M8Probe pass; `eval/m8b/run_all.log`). The CNF is byte-identical to `5820197`'s on the 36 named cases
  and the 18 SPEC 7.3 encodings. `SolveBySat/` is unchanged. DIAG.md regenerates byte-identically.

### 8c-1: node bounds and exclusive pairs (M8_PLAN 3.4, 3.5, 4.4; 25 November 2026)

- **Plan.** Section 3 (the scale design), amendment 4.4, the status line and the 8c row were put into
  M8_PLAN.md as written; md5 `340bcac47ae6a647805c057a70e069a4` as required (`ebbda27`).
- **Machine checks.** `git pull`: up to date. `vm.overcommit_memory` = 1; the memory controller is delegated, and a
  400 MB allocation under `MemoryMax=200M` was killed (exit 137); 6.3 GB available. `Test/run_all.sh` before
  any change: **not a clean record** (`eval/m8c1/run_all_start.log`). *Slip:* bash reads a script as it runs, and
  I edited `Test/run_all.sh` and rebuilt the test executables while it ran. Only M0 (902/902), M1 (19/19) and M4
  (4/4) ran on the code before the change; the rest ran on the new code (flags off by default) and the new
  8c-1 sections, and passed (exit 0). The clean records are the two runs below.

#### The scope term e(c), checked first (4.4)

- `NodeBounds` (in `SolveBySat/Encode.lean`) computes d, s, cs and cd = min over c ▷ g of max(d(g), e(c)).
  `M8Diag.models` checks each decoded node against it as well as against 8b's bounds.
- The 64 proved 8a runs and the 26 named cases with a proof (the 36 named cases have 26 proofs; 8b's
  `specs_named.jsonl`) were re-solved at their N with both flags off (`eval/m8c1/models/`): 90/90 SAT, every
  proof kernel-checked, skeletons equal to 8b's. **All 492 `gp` and `cl` pairs pass the bounds with e(c): 0
  violations** (and 0 against 8b's). 108 of those nodes apply a local clause, so e(c) is exercised.

#### R1: the argument of 3.4.2, checked against the encoding

Write c ▷ g when c passes 6.4's static tests for g (kind filter, predicate symbol and arity) and, for a
built-in clause local to g₀, g = g₀. The claim: in every model of the CNF, a node α with `gp(α, g)` has
depth(α) ≥ d(g) and α + s(g) ≤ N, and a node with `cl(α, c)` has depth(α) ≥ cd(c) and α + cs(c) ≤ N.

- **The tree.** `act(0)` and `gp(0, root)` are units; `act` is downward closed (`act(β) ⇒ act(β − 1)`); each
  active β ≥ 1 has exactly one `y(α, β, k)` (6.2: at least one, at most one over all (α, k)), with α < β and
  α active. So the active nodes form a tree rooted at 0 with parents at smaller indices. Each active node has
  exactly one `gp` and one `cl` (6.1: at least one each, at most one each, and `gp`, `cl` imply `act`).
- **Which g a node solves.** `cl(α, c) ∧ y(α, β, k) ⇒ gp(β, g_k)` for k a premise or data index (6.2, 6.9),
  and `¬cl(α, c) ∨ ¬y(α, β, k)` for any other k. The root is no clause's premise, so only node 0 solves it.
- **Which c a node applies.** 6.4 emits `¬gp(α, g) ∨ ¬cl(α, c)` when c fails the kind filter or the symbol test
  for g. A built-in clause c of g₀: `cl(β, c) ⇒ u(β, β)` and `u(β, β) ∧ cl(β, c) ⇒ gp(β, g₀)`, so β solves g₀.
  So the clause c at α satisfies c ▷ g for the g that α solves.
- **Scope (e(c)).** For c local to g₀: `cl(α, c) ⇒` some `u(α, γ)` with γ ≤ α, and `u(α, γ) ∧ cl(α, c) ⇒
  gp(γ, g₀)`; `u(α, γ) ⇒ anc(γ, α)` for γ < α; `anc(γ, β) ∧ y(α', β, k)` forces α' = γ or `anc(γ, α')` with
  γ < α' (the clause for α' < γ forbids the rest). By induction down the parent chain, γ is α or an ancestor of α.
  So depth(γ) ≤ depth(α), and γ solves g₀.
- **Depth, by induction on depth.** Node 0: d(root) = 0. A node β with parent α applying c and solving g′: α's
  depth is at least d(g′) (induction), and at least d(g₀) = e(c) for a local c (γ above has smaller depth,
  induction). So depth(β) = depth(α) + 1 ≥ 1 + max(d(g′), e(c)) ≥ d(g_k), because the fixpoint d satisfies
  d(g_k) ≤ 1 + max(d(g), e(c)) for every g with c ▷ g. Parents have smaller indices, so depth(α) ≤ α.
- **Size, by induction on the subtree.** Every premise index of the clause at α has a child (6.2); children of
  one node are distinct, and subtrees are disjoint; data children (6.9) only add nodes. So the subtree of α has
  at least cs(c) ≥ s(g) nodes, all with indices in [α, N), and α + s(g) ≤ N (α + cs(c) ≤ N for `cl`).
- Only structural clauses (6.1–6.3, 6.4's static clauses, 6.9) are used, so the bounds hold in every model,
  not only in decoded proofs. Unification only adds conditions; ignoring it keeps d, s, cs lower bounds.
- **No flaw found.** Two refinements of 8b's M4 argument, both from the clauses above: the scope term, and
  the built-in restriction (8b's M4 let a built-in clause match every g with its symbol).

**What the flag does (3.3, 3.4.3).**
- After the structural variables are allocated (numbering unchanged), each dead `cl(α, c)` and `gp(α, g)` gets
  a unit clause `¬x` (family "11 node bounds") and is replaced by the constant false (`CNF.kill`). The clause
  builder folds it everywhere; every place that would allocate for a false literal skips it: the object graph
  (no rigid, value or type-template object of a dead owner), matching (6.4, 6.9) under a dead pair,
  parent links under a dead `cl`, introducer links under a dead `cl`, eigenvariable codes of a dead `gp`, the
  occurs and escape clauses of objects never built, the scope clauses of a dead `cl`, groundness (6.8) of a dead
  `cl` and every candidate whose activation literal is dead, and the pair loop (dead objects are not in it).
  At-most-one over `cl(α, ·)` and `gp(α, ·)` leaves out the false members (equivalent).
- **Exact.** If F ⊨ ¬x then F ≡ F[x := false] ∧ ¬x. Every skipped clause contains ¬x for a dead x (so it is
  satisfied), or is a clause whose only other literals are auxiliaries that appear nowhere else (`sv`, `sm`,
  `dⱼ`, the less-than chain of an object never active), which can be set false.
- **Ground objects stay.** A dead owner's ground subterms are still built (`buildGroundParts`, in the same
  order), so the ground objects, their ids and the decomposition pairs between ground and live objects are
  exactly those without R1. Ground objects are always active and are candidates, so dropping them would not
  be an exact reduction.
- **Width (3.4.3).** `idx` counts the objects built, now only live ones. This is not literally model-preserving
  (fewer bits), but it is exact for the answer: soundness does not depend on the width, and SPEC 5.3's
  completeness argument (each class of active objects needs its own code within its symbol) only counts
  objects that can be active, which are live. `rank` is unchanged (static).
- **Early exit.** If gp(0, root) is dead (s(root) > N, or s(root) = ∞), `encode` returns one empty clause (family
  "11 node bounds") and `info.earlyExit`; nothing else is built. The tactic then fails with the no-proof message
  before solving; with `verbose` it logs "early exit (node bounds): every proof has at least k nodes, more than
  N = …" (or "no proof tree exists at any N"). The tactic takes one N, so there is no N loop to start at
  s(root); the harness's N loop still runs from 1 (the rerun compares per N with 8a) and records an
  `early_exit` row per N below s(root).
- **The decoder** is unchanged: it reads `cl`, `gp` through `BLit.eval` (a constant false evaluates to false)
  and looks up no label; groundness witnesses exist only for live (α, c).
- Flags (`EncodeOptions`): `nodeBounds`, `exclusivePairs` (off by default until step 11), and for the mutation
  checks only `boundsScope` (default on), `boundsTight`, `exclusiveMutant` (default off), like `scope`,
  `occurs`, `openBit`. `allOff` and the configuration `none` switch R1 and R2 off; new configurations `bounds`,
  `exclusive` (each alone, for `Test/refinements.sh`) and `m8off`, `r1`, `r1r2` (the 4.4 settings).
  Tactic options `solve_by_sat.nodeBounds`, `solve_by_sat.exclusivePairs` (defaults from `EncodeOptions`; off
  when `solve_by_sat.refinements` is off), and `solve_by_sat.checkBounds` (testing only: the model check).

#### R2: the argument of 3.5

- Two objects at one node α whose activation literals are two different members of one at-most-one group
  (`cl(α, c)`, `cl(α, c′)`, c ≠ c′, covering head, value and clause-side type-template objects; or `gp(α, g)`,
  `gp(α, g′)`, covering goal-side objects) are never active together: 6.1 has at-most-one over each group.
- Their pair's clauses are `¬act(o) ∨ ¬act(o′) ∨ d₁ ∨ … ∨ sm` (or, pruned, `¬act(o) ∨ ¬act(o′) ∨ ds`), the
  `dⱼ` definitions and `sm ⇒ children equal`. The first is implied by the at-most-one; `sm` and the `dⱼ` occur
  positively only there, so setting them false satisfies the rest. Labels of inactive objects are only
  constrained under their activation literal, so sharing a label does no harm. So the clauses can be left out.
- A goal object and a head object at the same node (`gp(α, g)` with `cl(α, c)`) are active together whenever
  α applies c to g; the mutation applies R2 to them and must be caught.

#### Tests (3.1, 3.4.5, 3.5), in `Test/run_all.sh`

- **Off-switch** (`Test/m8c1_offswitch.sh`): with both flags off and every other option at its default, the 54
  encodings of `eval/m8b/dimacs_md5.txt` are byte-identical: 54/54. The 8b DIMACS writers (`eval_run dimacs`,
  `m8b_dimacs73`) now pin the two flags off explicitly.
- **Identical answers.** `test_m1` (plain and binder differentials, 7,500 comparisons each) and `test_m5` (data,
  15,000) with the configurations `m8off`, `r1`, `r1r2`: 0 mismatches in all nine runs; the forest tests T1–T9
  give their exact minimal N in each. The Lean suite in the three settings (`Test/m8c1_lean.sh`, the flags set
  with `-D`): every file passes, and the number of decoded proofs per file is the same.
- **Mutation checks** (in the default configuration of `test_m1` and `test_m5`):
  - R1's size bound tightened by one: every test with a proof fails at its minimal N: forest tests 8/8, plain
    556/556, binders 503/503, data 825/825.
  - e(c) dropped: 0 mismatches (7,500 + 7,500 + 15,000 comparisons), and no CNF is smaller than with e(c)
    (4,351 + 4,551 + 7,852 of the encodings are larger, the rest equal).
  - R2 on a goal object and a head object at one node: mismatches in all three differentials (e.g. plain seed
    1209 N 3, binders seed 576 N 1, data seed 770 N 3: the reference says no proof, the mutant finds one).
- **Model check.** `solve_by_sat.checkBounds` (testing only) checks every node of every decoded proof against
  R1's bounds; the Lean suite runs with it in all three settings (meaningful with R1 off) and passes, as do the
  90 models above.
- **`countOnly` parity** on the 11 SPEC 7.3 instances with R1, and with R1 and R2, on: 44/44 (with all on and all
  off). At 9 lemmas, N = 12: 5,126,687 clauses all on, 4,336,477 with R1, 4,207,117 with R1 and R2.
- **Recount.** 8b's diagnostics mirror R1 (dead owners get only ground parts, dead candidates and (α, c) are
  skipped) and R2 (the same groups); new checks: R1's unit clauses equal the dead pairs, R2's skipped pairs equal
  the encoder's. `test_m8diag` adds a hand count on the forest K (in its header): at N = 3, 4 dead `gp` and 4 dead
  `cl`, 8 units, rigid objects 6 → 3, full pairs 21 → 6 (R1) → 5 (R1 and R2), R2 alone 3 pairs skipped, `sv`
  48 → 15; at N = 1 the early exit. 41/41.
- `Test/M8C1Lean.lean` (new, in the Lean suite): the early exit with and without verbose, with R1 off, with
  `refinements := false`, s(root) = ∞ (`False`), and L1 with the model check.
- **Test changes, none weakened.** Under R1 two kinds of exact-output guard differ, with the same answers:
  - 7 `#guard_msgs` on failing calls under `verbose` (M2:102; M3:49, 54, 59, 106, 122, 136; M5Lean:115) see the
    early exit's extra info line. Each original is pinned to both flags off (its context when it was written)
    and gets a twin with R1 on whose expected output adds that line. The error message is the same in both.
  - M8Probe's `#print P2` pins the exact term; R1's CNF finds another 5-node proof
    (`Eq.symm (f.congr x y h)` instead of `f.congr y x (Eq.symm h)`). P2 is pinned to both flags off, and an
    unpinned example proves it at N = 5 in whatever setting runs.
  - `Test/refinements.sh` gains `bounds` and `exclusive` (each alone); not run in 8c-1.
- **Clean regression run, flags off by default** (`eval/m8c1/run_all_flags_off.log`, during the N = 10 sizes):
  exit 0. M0 902/902, M1 26/26, M4 4/4, M5 13/13, `countOnly` 44/44, M8 diagnostics 10/10 and 41/41; the three
  settings, the off-switch and the Lean suite as above.

#### Harness (milestone 8c-1)

- `eval_run sizes8c SPECS RESULTS STARTED N off,r1,r1r2`: `countOnly` counts per family per (point, setting), with
  R1's excluded pairs computed from the bounds (also at the early exit). `eval_run diag … N SETTING`: 8b's
  sections plus `r1`, `m6_r3`, `m6_r4`, `m7`, with the setting's flags.
- `SOLVE_BY_SAT_EVAL_FLAGS` (comma list `nodeBounds,exclusivePairs`; unset: both off, whatever the defaults) sets the
  flags of `runSat` and `runSizes`; each result records `enc_flags`. `SOLVE_BY_SAT_EVAL_COMPARE` names a reference
  results file; the shard then applies 4.4's exactness stop rules to each result (exit 6). Checked on a two-goal
  test against a falsified reference: the stop fires.
- The N loop records an `early_exit` row per N below s(root); no solver is called.
- `Test/m8c1_run.py` (sizes, diag, the 4.4 checks after every chunk of 20 points, status, publish) and
  `Test/m8c1_full.sh` (detached: sizes N = 5, diag N = 5 with R1 and R2, the rerun, sizes N = 10).

#### Measurement definitions (3.9)

- **M6, kinds.** Each decomposition pair is counted under the two object kinds (rigid position, value object,
  type-template object, ground object) and the class of its symbol (level if it starts with `lvl:`, else term).
- **M6 for R3.** For each kept candidate that gets a typing clause, the two type templates are renamed apart
  (`L|` and `R|` prefixes; the same prefix when the candidate is a clause-side object at the same node, the same
  frame) and unified (first order, occurs check; `mgu` in `Test/M8Diag.lean`). The idempotent most general unifier
  gives one equation x = σ(x) per bound variable, counted as slot (σ(x) a variable), ground, or residual (σ(x)
  has structure and variables); residual objects count σ(x)'s non-ground application nodes. Memoised on
  (variable, candidate type template, same frame). Computed only, never built.
- **M6 for R4.** Λ₀: the ground level terms occurring in the forest (targets, heads, values, every type template,
  ground terms and their types). Level templates: its non-ground level subterms. Each of N rounds adds every
  instance of every template with its variables taken from the current Λ; it stops early when a round adds
  nothing. Cap 100,000: if Λ, or the assignments of one template, would exceed it, the point is "over the cap".
- **M7.** A clause variable b of c is *rigidly matched* when some occurrence of b in head(c), at path π, has, for
  every goal position g with c ▷ g, a subterm of tgt(g) at π that is neither a variable nor open. Other classes:
  in the head but not rigidly matched; not in the head; no goal position matches c. Counted on the groundness
  clauses of each slot (candidates and the at-least-one clause).
- *Bug, found and fixed during the run:* the first Λ code built a template's assignment product before checking
  the cap, and 32 diag points ran out of memory there (`last_section` m7). The run was stopped by PID, the check
  moved before the product, the 32 records and their partial sections removed, and the run resumed. A point that
  finished before is unaffected (over the cap either way). Recorded in `eval/m8c1/driver.log`.

#### The run (`eval/m8c1/`, from `37f6646`; report `SCALE.md`)

- Time projected before step 6: about 21 h (N = 5 sizes 1.5 h, diag 1.2 h, rerun 6 h, N = 10 sizes 12.7 h, from 8b's
  times and an 8-point N = 10 sample). Under 24 h, so run detached as planned.
- **Sizes at N = 5:** 1,200/1,200 records, no memout; 1.55 h. **Every check of 4.4 passes at every point**: the
  flags-off count equals 8b's `total_clauses` (400/400); with R1, and with R1 and R2, the clauses less R1's units are
  within 8b's total less the dead shares (pooled 1,282,642,144 / 1,198,819,484 of 1,498,749,386 with the rules,
  242,921,744 / 233,138,799 of 276,055,055 without); R1's excluded pairs are at least 8b's (83 and 79 more pairs:
  e(c) and the built-in restriction). 14 points take the early exit at N = 5 (1 with the rules, 13 without).
- **Pooled at N = 5:** R1 shrinks the CNF 2.34× with the rules (3.24× without); R1 and R2 2.50× (3.38×);
  per point median 2.05 (1.78). Groundness 2.15× (2.54×) with R1; decomposition 2.78× (3.58×) with both.
- **M6–M8 at N = 5 with R1 and R2:** 400/400 points, recount checks all equal. Decomposition is 58% of the clauses
  with the rules (82% without), groundness 39% (15%). Type-template objects take part in 80% of decomposition with
  the rules (77% without); level symbols are 38% (12%). R3's solved forms average 0.77 residual objects per typing
  clause; 61% (65%) of the typing clauses need none. |Λ| median 12 (2), max 476, but 62 (32) points are over the cap.
  Rigidly matched variables carry 0.1% (5.8%) of groundness.
- **Rerun of 8a with R1 and R2** (`eval/m8c1/rerun/`; 1.82 h runs, 0.45 h sizes; 8a 2.19 h and 0.94 h): 200/200, **no
  stop** (4.4's exactness rules and 2.5). 64/64 of 8a's proofs again at the same N; 7 new proofs, all controls
  (6 from 8a crashes, 1 from a timeout); 3 crashes became "no proof up to N = 10"; 97 runs changed outcome or last
  N, mostly reaching a larger N before their limit. No goal proved in 8a ended at a limit at or before 8a's N.
  Where both answered the same N (435 pairs): clauses 2.27×, encoding 2.26×, solving 1.75× pooled (per pair
  median 3.56, 2.66, 2.00). 49 per-N records are early exits. The first two minutes of the rerun overlapped with
  a `run_all` that I then stopped, so as not to disturb the solving times.
- **Sizes at N = 10:** 1,200/1,200 records, no memout and no crash in any setting (8.4 h, overlapping a
  `run_all`). Pooled, R1 shrinks the CNF 1.64× with the rules (2.06× without), R1 and R2 1.70× (2.11×); per point
  median 1.50 (with the rules). The share removed is smaller than at N = 5: fewer (α, c) pairs are excluded when
  N is larger (median 20% of `cl` pairs against 33%).
- **The early exits** (14 points at N = 5 and the same 14 at N = 10, 1 with the rules and 13 without) all have
  s(root) = ∞: no proof tree exists at any N (by the static tests of 6.4, ignoring unification).
- *Surprise:* M7 shows R5 would reach little (0.1% of groundness with the rules, 5.8% without), and R4's Λ blows
  past the cap at 62 (32) points: max-templates over a dozen ground levels grow fast within N rounds.

#### Defaults (step 11, amendment 4.4)

- Every check of steps 2 to 8 passed, so `EncodeOptions.nodeBounds` and `exclusivePairs` are now `true` by default
  (and with them the tactic options). Pinned to both flags off, so they keep building what they built: the 8b tools
  (`eval_run dimacs`, `diag-models`, `diag` without a setting, `m8b_dimacs73`), milestone 7's `eval_scaling`
  configurations and `eval_numerals`, 8b's L1 hand count and K's "flags off" case in `test_m8diag`, and `test_m4`'s
  milestone 4 check, which gains an R1-and-R2 loop (each label allocated once, cached, width W; 7/7). `eval_run
  run|sizes` take the flags from `SOLVE_BY_SAT_EVAL_FLAGS` (unset: off). `bench` keeps its named configurations:
  `all` now includes R1 and R2 (`m8off` gives SPEC 7.3's encodings). SPEC.md is not edited (4.4: it is revised in
  the claude.ai project).
- `eval/m8c1/SCALE.md` regenerates byte-identically, plain and under `PYTHONHASHSEED` 1 and 777 (md5 `776ef317873b`).
- `eval/m8c1/lean_three.log` is the first three-setting run, before the guard changes (it records the failures
  listed above).
- **Regression (end of 8c-1):** `Test/run_all.sh` exit 0 with R1 and R2 on by default (`eval/m8c1/run_all_defaults.log`):
  M0 902/902, M1 26/26 (the R1 and R2 mutation checks fire), M4 7/7, M5 13/13, `countOnly` 44/44, M8 diagnostics
  10/10 and 41/41; M2, M3, M4Lean, M5Lean, M7Lean, M8Probe, M8C1Lean pass; the differentials with `m8off`, `r1`,
  `r1r2` have 0 mismatches; the off-switch gives 54/54 DIMACS identical to 8b (and so to `5820197`); the Lean suite
  passes in the three settings with the model check. Before the flip, the same suite with the flags off by default:
  exit 0 (`eval/m8c1/run_all_flags_off.log`).

### 8c-2a: R3 simulation (M8_PLAN 4.5; 26 November 2026)

- **Plan.** The status line and amendment 4.5 were put into M8_PLAN.md as written; md5
  `5d61ad6e4a04bf869caf26c7196ff25a` as required (`70b3db3`).
- **Machine checks.** `git pull`: up to date. `vm.overcommit_memory` = 1; the memory controller is delegated, and a
  400 MB allocation under `MemoryMax=200M` (`MemorySwapMax=0`) was killed (exit 137); about 6 GB available. The
  milestone 7 checks that need `m7-data` were not rerun (as in 8a to 8c-1). `Test/run_all.sh` before any change, with
  nothing edited or rebuilt while it ran: **exit 0, a clean record** (`eval/m8c2a/run_all_start.log`, 137 min): M0
  902/902, M1 26/26, M4 7/7, M5 13/13, `countOnly` 44/44, M8 diagnostics 10/10 and 41/41, the three settings with 0
  mismatches, the off-switch 54/54, the Lean suite in three settings.
- `SolveBySat/` is unchanged; R3 is not built in the tactic. All new code is in `Test/` (diagnostics only).

#### Definitions used by the simulation (`Test/M8Diag.lean`, "8c-2a")

- **Triangular solved form.** `M8Diag.triangular` runs the unifier's `go` loop (the same order as `mgu`) and keeps
  its bindings as they are made, before `resolve` applies them to each other. The two templates are renamed apart
  as in 3.6.1, with the prefixes `L|` (the slot variable's type) and `R|` (the candidate's type); when the
  candidate shares the slot's frame (`sameFrame`: a rigid or slot of the clause side, or a value, at the same node)
  both get the same prefix, as the encoder's typing clause does. Since `walk` only follows variable bindings, every
  right side is a subterm of one of the two renamed templates.
- **Kinds of right side.** *slot*, a variable (⟦t⟧ is that variable's slot); *ground*, a ground term (⟦t⟧ is its
  ground object); *shared residual*, anything else (⟦t⟧ is the type-template object of that subterm).
- **Path rule.** A shared residual is located by `firstPath`: first in the L template (the slot's type, owner the
  slot's clause or goal), then in the R template (the candidate's type, its owner); within a template in pre-order,
  a node before its arguments, arguments left to right. The first occurrence gives (template, owner, node, path).
  A right side found in neither is an *anomaly*; there were none at any point, in either setting.
- **Retained.** The ⟦t⟧ objects of the shared-residual bindings of every kept candidate at that point and N, and
  every type-template object below one (`closeBelow`). The other type-template objects are not built: they leave
  the pair loop (decomposition) and their occurs, escape and rank clauses go. Slots and ground right sides need no
  type-template object.
- **Typing clauses.** Each is replaced by one `sv ⇒ L(x) = L(⟦t⟧)` per binding, with the encoder's equality gadget
  (`eqUnder`). A candidate whose templates do not unify is left out, with its groundness clauses.
- **Kept as today.** Ground objects stay (as in R1: they are always active, and are candidates). The label widths
  (`SB`, `IB`, `RB`) are today's: the projection credits R3 neither with a narrower `rank` nor with a narrower
  `idx` (fewer objects), as 4.5 asks.
- **Counting.** `simEncode` is a copy of `encode` in the counting CNF with an R3 switch. With R3 off it must equal
  `encode`. Variables per family are attributed by sampling `nVars` at each family switch, with the structural
  variables under "0 structural". Decomposition clauses are counted per pair by the kinds of the two objects and
  the symbol class (term or level), as M6 does.
- **The model check** (`M8Diag.r3ModelCheck`, `eval_run r3-models`). The decoded substitution is read back from the
  model's labels: each label value maps to a representative active object (rigid, type-template, value or ground)
  or to an eigenvariable code, and the term is built from it, with ground children read as their own term. For each
  chosen candidate (its `sv` true) with a typing clause, every triangular binding x ↦ t is checked structurally,
  σ(x) = σ(t), and by label, L(x) = L(⟦t⟧). Two representatives of one label value that read back as different
  terms are counted as read-back conflicts.

#### Results

- **Hand count** (`test_m8diag`, the forest R in `Test/M8DiagTest.lean`'s header: a polymorphic lemma `∀ A (X :
  L(A)) (Y : A), P(X, k(Y))` against a goal `P(e, k(u))`, N = 1): 10 typing clauses, 9 of which unify and 1 does
  not (Y against k(Y), same frame: occurs check); bindings 3 slot, 2 ground, 3 shared residual (1 in L, 2 in R);
  4 type-template objects built, 3 retained; `sv` 11 → 10; full pairs 7 → 4. In the model, 2 chosen typed
  candidates, 2 slot bindings, which hold. With R3 off, `simEncode` equals `encode` on R, K, SPEC 7.3 (1, 5 and 9
  lemmas), L1 and D3 at several N with four option sets. 91/91.
- **The model check (stop rule): passed.** 90/90 models solved, kernel-checked, skeletons equal to 8c-1's. 276 chosen
  candidates with a typing clause; 399 bindings checked (slot 149, ground 237, shared residual 13): 0 failures, 0
  label mismatches, 0 unreadable, 0 read-back conflicts. 307 s.
- **Consistency: all pass.** With R3 off the replay equals 8c-1's R1-and-R2 counts (clauses, variables, every
  family) at 400/400 points at both N, and the pooled table of 4.5 exactly. At N = 5 the typing clauses equal M6's
  per point (4,422,137 and 334,786; templates that do not unify 6,304 and 1,378), and the decomposition by kinds
  equals M6's. The off-switch: 54/54 DIMACS files byte-identical to `eval/m8b/dimacs_md5.txt` after the runs.
- **The runs.** 400 points at N = 5 (0.58 h) and N = 10 (4.15 h), R3 off and on, under the 2.5 GB cap, one process
  at a time: no memout. The projection before the start was about 5 h (an 8-point sample ran 1.8 to 1.9 times 8c-1's
  encode time).
- **The decision rule.** At N = 5 with the rules, R1, R2 and R3 project 1,189,864,226 clauses against 1,198,832,528:
  ratio 0.9925, above 0.8. Without the rules 0.8880; at N = 10, 0.9820 with the rules and 0.8667 without.
  `eval/m8c2a/R3SIM.md` (from `python3 eval/m8c2a/report.py`) regenerates byte-identically, twice and under
  `PYTHONHASHSEED` 1 and 777 (md5 `f7b5871a9dc8`).

#### Surprising, and deviations

- **Little is dropped with the rules.** Of 59,757 type-template objects at N = 5, 56,159 (94.0%) are retained: most
  lie below a ⟦t⟧ of some binding (36,337 are ⟦t⟧ themselves). Decomposition falls 3.3% (full pairs 5,148,456 →
  4,960,815). Without the rules 75.7% are retained and decomposition falls 14.1%.
- **Groundness grows** (2.9% with the rules, 3.4% without): there are more bindings than typing clauses (4,640,190
  against 4,422,137 with the rules), and each binding gets its own equality under `sv`.
- **The triangular split differs from M6's.** M6 counted equations of the idempotent solved form. Over both sets at
  N = 5, the triangular form gives the same number of equations (4,995,462) and the same unifiable count, but a
  different split: slot 755,698 against M6's 755,134; ground 2,395,489 against 2,395,577; residual 1,844,275 against
  1,844,751. A binding x ↦ y that `resolve` would turn into x ↦ f(…) stays a slot binding here.
- **Read-back artefact, fixed before the run.** The first model-check pass reported read-back conflicts in 9 named
  cases: ground leaf children have no label (labels are allocated lazily) and read as "?". Ground children are now
  read as their own term; after a rerun from scratch, 0 conflicts.
- **Timing file.** `eval/m8c2a/models/timing.json` was overwritten by the detached driver's no-op pass (2 s); the
  report takes the model-check wall time from `models/run.log` instead (the sum over every pass, 307 s).
- **Time.** The two N took 4.73 h together, against the projected 5 h.

#### Harness (8c-2a)

- `eval_run diag SPECS RESULTS SECTIONS N r3` (R1 and R2 on; sections `forest`, `r3_off`, `r3_on`), `eval_run
  r3-models SPECS RESULTS` (the model check, flags off, as `diag-models`), `Test/m8c2a_run.py` (`models`, `sim`,
  `check`, `status`, `publish`; stop codes 8 for the model check and 7 for consistency), `Test/m8c2a_full.sh`
  (detached: `setsid nohup Test/m8c2a_full.sh &`, log `eval/m8c2a/driver.log`), `eval/m8c2a/report.py`.

- **Regression (end of 8c-2a):** `Test/run_all.sh` exit 0 at `98884d7` plus this section, with R1 and R2 on by default
  (`eval/m8c2a/run_all_end.log`): M0 902/902, M1 26/26, M4 7/7, M5 13/13, `countOnly` 44/44, M8 diagnostics 10/10,
  41/41 and 91/91 (the R3 hand count and R3 off against `encode`); M2, M3, M4Lean, M5Lean, M7Lean, M8Probe, M8C1Lean
  pass; the differentials with `m8off`, `r1`, `r1r2` have 0 mismatches; the off-switch gives 54/54 DIMACS identical to
  8b; the Lean suite passes in the three settings with the model check. `SolveBySat/` is unchanged in 8c-2a. (A first
  end-of-stage run was cut off in `test_m5` by a power failure; this is a full rerun from scratch.)

### 8d: evaluation (M8_PLAN 4.6; 26 November 2026)

- **Plan.** The status line and amendment 4.6 were put into M8_PLAN.md as written; md5
  `3de303ee2a0a7ca24d0e00dbb5e367f5` as required (`4a64683`).
- **Machine checks.** `git pull`: up to date. `vm.overcommit_memory` = 1; the memory controller is delegated, and a
  400 MB allocation under `MemoryMax=200M` (`MemorySwapMax=0`) was killed (SIGKILL); about 6 GB available. The
  milestone 7 checks that need `m7-data` were not rerun (as in 8a to 8c-2a). `Test/run_all.sh` before any change, with
  nothing edited or rebuilt while it ran: **exit 0, a clean record** (`eval/m8d/run_all_start.log`, 88 min).
- `SolveBySat/` is unchanged. All new code is in `Test/` (harness only).

#### Inputs, sample and specs

- `eval/m8d/inputs/results.jsonl` and `specs_full.jsonl`, extracted from `m7-data` (`git show`): md5 `944cc58e…` and
  `f165d828…`, as 4.6 requires.
- Group sizes recomputed from the main-run records (key `main:`; 6,000 of the 6,300, R1b's 300 left out): crash_B
  490, crash_A 807, control_proved 976, control_no_proof 3,083, as in 4.6. All 1,297 crashes have `cause` `oom`.
  Milestone 7's crash records have no `id` or `tier` field (the driver writes them); the tier is the key's letter
  after `main:`.
- `eval/m8d/sample.tsv` with the 8a rule (SHA-256 of `"80401:<key>"`, ties by key): md5 `1f097a46210bd923e98ed24d9d15b7c2`
  and the two first keys of 4.6, at the first try.
- `eval/m8d/specs.jsonl` (md5 `c4d81f67bb28c1af5c3d289b3e4cea58`): each sampled goal's line of `specs_full.jsonl`
  with `baselines` false and one added field, `m8d_group` (ignored by `eval_run`), in sample order.
  `specs_pilot.jsonl` (md5 `16f7a29925da…`): its first 5 per group.
- Every sampled milestone 7 crash has a `last_N` (1 to 10) and phase `sat`; no milestone 7 timeout lacks per-N rows.

#### Harness (8d)

- **R1 and R2 on.** The harness's own default for the milestone 8 flags is off (8c-1), so `Test/m8d_run.py run` sets
  `SOLVE_BY_SAT_EVAL_FLAGS=nodeBounds,exclusivePairs`, the tactic's defaults. Every result records `enc_flags`.
- **Exactness (4.6)**, against `SOLVE_BY_SAT_EVAL_COMPARE=eval/m8d/inputs/results.jsonl`:
  - in the shard, 8c-1's `exactnessStop`, unchanged. `loadReference` now reads each record through `referenceOf`,
    which also treats a timeout without per-N rows as a crash (every N below `last_N` UNSAT), as 4.6 says; no
    milestone 7 record has that form, so 8c-1's reference is unchanged.
  - **Deviation: an exactness stop now exits 9** (in 8c-1 it shared 6 with the 4.2 and 2.5 stop rules); a record
    with both kinds of stop keeps 6. `Test/eval_driver.py` passes 9 through.
  - **Added: crash records written by the driver.** These never reach the shard's check. A crash at `last_N` = L
    passed every N below L without a proof, so the driver flags it (exit 9, the record gets `stop`) when the
    reference proved at N < L, or when the goal is not in the reference (`crash_exactness`).
  - **Tests** (in `Test/run_all.sh`): `eval_run exactness-selftest`, 13 hand-made cases (each of the three stop
    cases, also against a crash and a timeout reference, the early exit, and six agreements that must not stop),
    and `eval_driver.py exactness-selftest`, 10 cases (the crash-record check and `reference_of` against the Lean
    reading). Both pass.
- `Test/m8d_run.py` (`pilot-specs`, `run`, `projection`, `status`, `publish`) reuses `Test/m8a_run.py`'s `run` (the
  driver with the cap, the watchdog and crash records, then the `countOnly` sizes at N = 5 and the run's last N, each
  spec in its own capped process). `Test/m8d_full.sh pilot|full`, detached, publishes `eval/m8d` after every shard.
- `eval/m8d/report.py` writes `eval/m8d/EVAL8.md`; it recomputes the exactness rules from the records itself.

#### Pilot and projection

- The 20 pilot runs (20:31, 4.5 min of runs and 0.8 min of sizes): no stop. Projected per group as the larger of
  (a) the pilot's mean time per run, overhead and sizes included, times the group size, and (b) the pilot's ratio to
  milestone 7's N-loop time (`loop_ms`, or a crash's `elapsed_s` less its baselines' time) applied to the sampled
  goals' milestone 7 times: **1.9 h** for the 300 runs. Under 24 h, so the full run followed at once, in the same
  directory; nothing changed in between, so the pilot's runs count.

#### Results (`eval/m8d/EVAL8.md`, md5 `55736ef45bf8…`)

- **Stops: none.** The exactness rules, recomputed by the report, find 0 disagreements. Every new proof was decoded
  and kernel-checked by the harness.
- **crash_B:** 4 proved (4.0%, Wilson [1.6%, 9.8%]), 34 certified "no proof ≤ 10" (34.0%), 4 timed out, 58 still
  crash (58.0%, [48.2%, 67.2%]). **crash_A:** 0 proved ([0%, 3.7%]), 36 "no proof ≤ 10", 5 timed out, 59 still crash.
  Every timeout is the solver's 20 s limit; no run hit the 300 s watchdog.
- **Controls:** 50/50 proved at milestone 7's N; 49/50 "no proof ≤ 10"; 608 N answered by both, all the same.
  The N loop takes 0.39 (proved) and 0.53 (no proof) of milestone 7's time.
- **The control at a resource limit:** `main:A/Bool.ite_eq_true_distrib` timed out at N = 10 (solver, 20 s), where
  milestone 7 answered UNSAT in 6.9 s. N = 1 to 9 agree (UNSAT); at N = 9 both took about 15 s, so this goal is near
  the per-call limit. 8d's CNF at N = 10 is smaller (2,223,377 clauses against 2,550,846); the solver's time on it is
  not. A resource limit, not a stop (4.6).
- **Time:** runs 1.56 h, sizes 0.40 h (projected 1.9 h).

#### Surprising

- **Most crashes still crash, but later.** Of the 117 that still crash, 96 reach a higher N than in milestone 7, and
  none a lower one (median last N 7 against 6).
- **The `countOnly` sizes never hit the cap**, even at the N where a run crashed (585 records, all counted). The
  crashes are in building or solving the CNF, not in counting it.
- **Early exits certify quickly.** 14 crash goals (9 in B, 5 in A) and 7 no-proof controls exit early at every N:
  "no proof at any N", in well under a second, where milestone 7 crashed or solved ten CNFs.
- **The new proofs are all Tier B** (N = 4, 5, 5, 9); crash_A has none.
- **Decomposition** is 92% (B) and 84% (A) of the crash groups' clauses at N = 5, and groundness grows with N (to
  20% and 29% at the last N).
- **Regression (end of 8d):** `Test/run_all.sh` exit 0 at `d5776b3` plus this section, with R1 and R2 on by default
  (`eval/m8d/run_all_end.log`, 83 min): M0 902/902, M1 26/26, M4 7/7, M5 13/13, `countOnly` 44/44, M8 diagnostics
  10/10, 41/41 and 91/91; the exactness self-tests 13/13 (Lean) and 10/10 (driver); M2, M3, M4Lean, M5Lean, M7Lean,
  M8Probe, M8C1Lean pass; the differentials with `m8off`, `r1`, `r1r2` have 0 mismatches; the off-switch gives 54/54
  DIMACS identical to 8b; the Lean suite passes in the three settings with the model check. `SolveBySat/` is unchanged
  in 8d.

### End of milestone 8: spec, archive tag and merge (M8_PLAN 4.7; 27 November 2026)

- **Checks before any edit.** `git pull` on `m8`: up to date at `a31d7ea`. `lake build` succeeds. Machine: the
  cgroup memory controller is delegated, `vm.overcommit_memory = 1`, `systemd-run --user` and `systemctl --user`
  work, the bundled CaDiCaL is 2.1.2; 7 GB RAM. `M8_PLAN.md` had md5 `3de303ee2a0a…`, as required.
- **Plan.** The status line and amendment 4.7 were added to `M8_PLAN.md` exactly as given; md5 `37e4d7e140e0…`,
  as required, ending in a single newline. Committed on `m8` (`2dfa75c`).
- **Spec.** The owner's revised `SPEC.md` was on `origin/main` (`3ac2e8f`, after `6a6789d` deleted the old one),
  not in this working tree, so it was copied from there, as at the end of milestone 7. md5 `550956e3c0c2…`, as
  required. Committed on `m8` ("SPEC.md: fold in milestone 8", `2512553`); `m8` pushed.
- **Archive tag.** `m8-data` (annotated: "Milestone 8 data, archived; the reports under eval/m8a to eval/m8d
  regenerate here"; tag object `c38983d`) on `2512553`, the head of `m8`, pushed. Nothing more is committed to `m8`.
- **8d's crash records and the flags.** The flags were set process-wide (`SOLVE_BY_SAT_EVAL_FLAGS`, set in `Test/m8d_run.py`'s
  environment and inherited by the driver and every shard), so the 117 crash records without `enc_flags` still ran with R1 and R2.
- **Merge.** Branch `m8-merge` from `origin/main` (`3ac2e8f`), `git merge --no-ff --no-commit m8-data`. No
  conflict: `SPEC.md` is the same on both sides.
  - *Kept outside `eval/`:* everything from `m8-data`.
  - *Kept in `eval/`:* milestone 7's `report.py`, `merge.py`, `reviews/` and `README.md` (rewritten for both
    tags); in each of `eval/m8a/` to `eval/m8d/` the report and its `report.py` (`m8a/PROBE.md`, `m8b/DIAG.md`,
    `m8c1/SCALE.md`, `m8c2a/R3SIM.md`, `m8d/EVAL8.md`); the fixtures `eval/m8b/specs_named_dimacs.jsonl` and
    `eval/m8b/dimacs_md5.txt`; and the new `eval/run_all_m8_merge.log`.
  - *Fixtures, found by reading the scripts:* of what `Test/run_all.sh` runs, only `Test/m8c1_offswitch.sh` reads
    files under `eval/` (the two above). `Test/m8c1_lean.sh` and the off-switch only make scratch directories in
    `eval/`; the test executables, the Lean files and the exactness self-tests read nothing there. The other
    `eval/m8*` paths named in `Test/` are in the stage drivers (`m8*_run.py`, `m8*_setup.py`, `m8*_full.sh`),
    which are not tests. The run below confirms it: no test needed a removed file.
  - *Removed from the merged tree* (they stay on `m8-data`): 239 files, 33.2 MB.

| path | files | size |
| --- | --- | --- |
| `eval/m8a/` (top level) | 12 | 523.3 kB |
| `eval/m8a/full` | 14 | 776.6 kB |
| `eval/m8a/inputs` | 10 | 6.7 MB |
| `eval/m8a/named_check` | 5 | 48.5 kB |
| `eval/m8a/named_check_4.1` | 5 | 48.5 kB |
| `eval/m8a/pilot` | 9 | 63.5 kB |
| `eval/m8b/` (top level) | 4 | 211.5 kB |
| `eval/m8b/inputs` | 3 | 41.7 kB |
| `eval/m8b/models` | 3 | 49.2 kB |
| `eval/m8b/points` | 4 | 1.4 MB |
| `eval/m8c1/` (top level) | 6 | 85.0 kB |
| `eval/m8c1/diag_N5` | 23 | 2.3 MB |
| `eval/m8c1/models` | 3 | 52.9 kB |
| `eval/m8c1/rerun` | 13 | 881.5 kB |
| `eval/m8c1/sizes_N10` | 23 | 1.2 MB |
| `eval/m8c1/sizes_N5` | 23 | 1.1 MB |
| `eval/m8c2a/` (top level) | 5 | 49.2 kB |
| `eval/m8c2a/models` | 4 | 33.0 kB |
| `eval/m8c2a/sim_N10` | 23 | 1.4 MB |
| `eval/m8c2a/sim_N5` | 23 | 1.3 MB |
| `eval/m8d/` (top level) | 8 | 232.5 kB |
| `eval/m8d/inputs` | 2 | 13.4 MB |
| `eval/m8d/runs` | 14 | 1.3 MB |
| **total** | 239 | 33.2 MB |

  - Files over 1 MB among them:
    - `eval/m8a/inputs/corpus.jsonl` (2.0 MB)
    - `eval/m8a/inputs/final.jsonl` (3.0 MB)
    - `eval/m8b/points/sections.jsonl` (1.3 MB)
    - `eval/m8c1/diag_N5/sections.jsonl` (2.1 MB)
    - `eval/m8c2a/sim_N10/sections.jsonl` (1.2 MB)
    - `eval/m8c2a/sim_N5/sections.jsonl` (1.1 MB)
    - `eval/m8d/inputs/results.jsonl` (11.0 MB)
    - `eval/m8d/inputs/specs_full.jsonl` (2.3 MB)
  - **`report.py` on `main`** (run on a scratch copy of the merged index, so that no committed file could change):
    - `eval/m8a/report.py`: exit 1, `IndexError` (no runs in `eval/m8a/full/`); writes nothing.
    - `eval/m8b/report.py`: exit 1, `IndexError`; writes nothing.
    - `eval/m8c1/report.py`: exit 0, and **overwrites `SCALE.md`** with a 960-byte stub ("No data" in each
      section, zero rows in the model table).
    - `eval/m8c2a/report.py`: exit 0, and **overwrites `R3SIM.md`** with a 2,792-byte stub.
    - `eval/m8d/report.py`: exit 1, `FileNotFoundError: eval/m8d/sample.tsv`; writes nothing.
    - The reports are unchanged, as asked. The two silent overwrites are a hazard on `main`: `eval/README.md` and
      CLAUDE.md say not to run the milestone 8 reports there, and how to undo it (`git checkout -- eval/`). A
      guard ("data is on tag m8-data") would be a one-line change to each script if the owner wants one.
  - CLAUDE.md now describes `main`: the layout, the data on `m7-data` and `m8-data`, that milestone 8 is done and
    R1 and R2 are on by default, and the harness notes that still apply (the harness's own default for the flags
    is off; `SOLVE_BY_SAT_EVAL_FLAGS`, `SOLVE_BY_SAT_EVAL_COMPARE`, exit 9).
  - `SolveBySat/` is `m8-data`'s, unchanged.
- **Regression (end of milestone 8, the merge):** on the merged tree (before the merge commit), `lake build` and
  `Test/run_all.sh` exit 0 (`eval/run_all_m8_merge.log`, 137 min on this machine): M0 902/902, M1 26/26, M4 7/7,
  M5 13/13, `countOnly` 44/44, M8 diagnostics 10/10, 41/41 and 91/91; M2, M3, M4Lean, M5Lean, M7Lean, M8Probe and
  M8C1Lean pass; the differentials with `m8off`, `r1`, `r1r2` (M1 20/20, M5 10/10 each) have 0 mismatches; the
  exactness self-tests 13/13 (Lean) and 10/10 (driver); the off-switch gives 54/54 DIMACS identical to
  `eval/m8b/dimacs_md5.txt` (from the kept fixtures); the Lean suite passes in the three settings with the model
  check, with the same proof node counts in each. No test needed a removed file. The code is `m8-data`'s, unchanged;
  the reports regenerate on `m8-data` (they were checked byte-identical at the end of each stage, and 8d's again by
  the owner).

## Milestone 9: rewriting first, then cases and induction (M9_PLAN.md)

### 9a-1: ↔ as equations (M9_PLAN 2; 27 November 2026)

- **Start.** `main` at `c3086d1`, pulled; `lake build` succeeds; machine checks as at the end of milestone 8 (cgroup
  memory controller delegated, `vm.overcommit_memory = 1`, `systemd-run --user` running, CaDiCaL 2.1.2, 7 GB RAM,
  8 cores). Start record `eval/m9a1/run_all_start.log`: `Test/run_all.sh` exit 0 at `c3086d1` (140 min), nothing
  edited or rebuilt in that tree while it ran. The 9a-1 work was done meanwhile in a separate worktree of `m9`.
- **Branch and plan.** `m9` from `main`. `M9_PLAN.md` as given, md5 `6cf1b0bc3118…`, as required (`889ec1d`).
- **Report guards** (milestone 8's hazard; `118c4cb`). Each `eval/m8*/report.py` now has a list `DATA_FILES` of the
  data files it reads, and its `__main__` block calls `require_data()` before `main()`: if one is absent it prints
  "the data for this report is on tag m8-data; see eval/README.md" and exits 1. `m8a`'s also checks its run
  folder's `results.jsonl`, `sizes.jsonl` and `header.json` (the folder is an argument). Nothing else in the scripts
  changed. The lists are exactly the files each script opened when run on `m8-data` (traced with a Python audit
  hook on `open`).
  - *On `m9`:* all five stop with the message, exit 1; the five reports' md5 sums are unchanged.
  - *On an `m8-data` worktree with the guarded scripts copied in:* all five regenerate byte-identically:
    PROBE.md `44a850dbd2b1…`, DIAG.md `97b344cade3d…`, SCALE.md `776ef317873b…`, R3SIM.md `f7b5871a9dc8…`,
    EVAL8.md `55736ef45bf8…`, as required.
  - `eval/README.md` and CLAUDE.md now describe the guard instead of the hazard.
- **What is built** (M9_PLAN 2.1; `000fe68`). `SolveBySat/` changes: `Compile.lean`, `Decode.lean`, `Tactic.lean`.
  - `CompileOptions` (new; `compile goal H (opts := {})`), with `iffEq` (default false) and the testing-only
    `iffEqMutant`. Every existing call of `compile` passes no options, so it builds exactly the forest it built.
  - `Split` gains `propEq` and `propEqSymm` (name suffixes `propext`, `propext_symm`). With `iffEq`, `splitPaths`
    appends `[propEq]` and `[propEqSymm]` to the paths of every `↔` head, after its other paths, recursively, so
    nested `↔` (in `∧` or `↔` heads, at any depth) get them too. Along such a path the head `A ↔ B` becomes
    `@Eq.{1} Prop A B` (or `B = A`), compiled like any atom: its sides are term templates (SPEC 4.5), and each path
    has fresh binders and its own premise goal positions (SPEC 4.2), as every split path has.
  - `Step` gains `propEq` and `propEqSymm`: the decoder builds `@propext A B e` and
    `@Eq.symm.{1} Prop A B (@propext A B e)`. Checked against 4.36: `propext : ∀ {a b : Prop}, (a ↔ b) → a = b`,
    `Eq.symm : ∀ {α : Sort u_1} {a b : α}, a = b → b = a`. `Lean.levelOne`/`levelZero` are deprecated in 4.36;
    `Level.one`/`Level.zero` are used.
  - *Dropped paths.* An `iffEq` path of a constant of H, or of a local hypothesis of a non-root goal position, that
    fails to compile is dropped with a note ("the ↔-as-equation path … is dropped"), restoring the compiler state, so
    the constant's or hypothesis's other paths and its acceptance are unaffected. A root hypothesis's paths already
    give a note each when they fail (milestone 3, amendment 2); the `iffEq` paths use that. In the 200 specs below no
    path was dropped and no constant's acceptance changed; the only case found by hand is a root hypothesis whose
    every path fails (tested in M9Lean).
  - *Tactic.* Option `solve_by_sat.iffEq` (default from `CompileOptions`, false) and `(iffEq := true|false)` in the
    call, after the optional `(nodes := N)` (fixed order; `(nodes := N)` is now `atomic`, so that `(iffEq := …)`
    alone parses). The value parses as a node of kind `token.true`/`token.false`. Testing-only
    `solve_by_sat.iffEqMutant`.
  - *`verbose`* prints "iffEq: K propext paths added (G from constants of H, L from local hypotheses)" **only when
    K > 0**. Decision: printed for every call, the line ("0 propext paths added") changed the guarded `verbose` output
    of many existing tests whose goals have no `↔` (in M2, M3, M4Lean, M5Lean and M8C1Lean) under `-Dsolve_by_sat.iffEq=true`; with the
    condition they pass unchanged.
  - *Harness.* `iffEq` in `SOLVE_BY_SAT_EVAL_FLAGS` turns the compile option on for `eval_run run|sizes`, in every
    `compile` call of a run (the goal alone, each constant alone, the whole); the harness's default stays off. A run
    with it records `iffeq_paths` [from H, local]. New read-only `eval_run iffeq-count SPECS OUT`. The other
    subcommands (`dimacs`, `diag`, …) compile with the options off.
- **Tests** (M9_PLAN 2.2).
  - *Off-switch.* `Test/m8c1_offswitch.sh` (in `run_all.sh`) builds the 54 encodings with the default options, so
    with `iffEq` off: 54/54 byte-identical to `eval/m8b/dimacs_md5.txt` (start and end records). The Lean suite and
    the differentials give the same answers as at `c3086d1` (below).
  - *`Test/M9Lean.lean`* (new, in `run_all.sh` and in the three-setting suite of `Test/m8c1_lean.sh`): the six tests
    of 2.2, each proved at N = 1 with `(iffEq := true)` and its one-node term guarded by `#print` (`propext
    Nat.not_le`, `Eq.symm (propext Nat.not_le)`, `propext h`, `Eq.symm (propext h)`, `propext h.right`,
    `propext (h 0)`); minimality: N = 1 is the least N, and N = 0 gives the no-proof message for each; with `iffEq`
    off each fails with "no proof with at most 8 nodes" (the off tests set the option explicitly, so the file also
    passes under `-Dsolve_by_sat.iffEq=true`); the option form; `(iffEq := false)` overriding the option; the default
    is false; the `verbose` counts (6 = 2 from H + 4 local) and a root hypothesis whose paths are all dropped.
  - *Mutation check* (`solve_by_sat.iffEqMutant`, the recipes swapped): each of the six fails with "decoder failed
    on a satisfiable CNF (bug)", the decoder's "the head B = A of h.propext does not unify with the target A = B"
    (and likewise for each); none produces a proof. The errors are guarded in M9Lean.
  - *The Lean suite with `iffEq` on* (`Test/m9a1_lean.sh`, new, in `run_all.sh`): every file passes with
    `iffEq` off and on, with the model check; decoded proofs per file the same in both (M2 6, M3 12, M4Lean 7,
    M5Lean 8; the other files print none), with the same node counts.
  - **A test that expects a failure now succeeds with `iffEq` on** (recorded, as asked): M8Probe's
    "no proof with at most 3 nodes" for P4 (`Q (¬ a ≤ b) → Q (b < a)` with the probe's rules). With `iffEq` the path
    `Nat.not_le.propext_symm` gives `(b < a) = (¬ a ≤ b)` in one node, so P4's minimal N is 3 instead of 4 (the
    saving M9_PLAN 2.2 predicts for the N = 2 goals of 8a). P3's and P4's exact `#print` guards change too (P3's proof
    becomes `propext Nat.not_le` instead of the probe's lemma). **The expectations are unchanged**: the three guards
    are pinned to `iffEq` off (`set_option solve_by_sat.iffEq false in`, a no-op under the default), as 8c-1 pinned
    exact guards to the flags off; the twins with `iffEq` on check P3 at N = 1 and P4 at N = 3, with N = 2 failing.
    For the owner to confirm.
  - *Differentials:* unaffected (their forests are generated directly); run in `run_all.sh`, 0 mismatches.
- **The 8a checks** (M9_PLAN 2.2; data in `eval/m9a1/`, `eval/m9a1/CHECKS.md` from `python3 Test/m9a1_check.py
  ../m8-data`). Inputs from an `m8-data` worktree (`Test/m9a1_setup.py`; md5 sums in `eval/m9a1/inputs.md5`;
  milestone 7's specs from `eval/m8a/inputs/specs_full.jsonl`, checked against its `MD5SUMS`).
  - *The count* (`eval_run iffeq-count`, milestone 7's H, `iffEq` on, `eval/m9a1/count.jsonl`): **158** `propext`
    paths from constants of H over the 200 specs, exactly twice 8a's `probe_propext` (79), and equal to it for
    **every** spec (0 differences); 56 specs, 77 constants. Paths from local hypotheses: **4**, all in
    `main:B/List.find?_eq_some_iff_append/67`. No path dropped; no accepted H changed.
  - *The 8 proofs* (`SOLVE_BY_SAT_EVAL_FLAGS=nodeBounds,exclusivePairs,iffEq python3 Test/eval_driver.py run
    eval/m9a1/specs_8.jsonl eval/m9a1/runs8`: milestone 7's specs with the baselines off, milestone 7's limits and
    cap, node bounds and exclusive pairs on): **all 8 proved at the expected N**, decoded and kernel-checked.

    | goal | N in 8a | N expected | N | proof |
    | --- | --- | --- | --- | --- |
    | `B/Std.DTreeMap.Raw.mem_of_mem_union_of_not_mem_left/5` | 1 | 1 | 1 | `Std.DTreeMap.Raw.contains_eq_false_iff_not_mem.propext` |
    | `B/BitVec.not_self_ne/2` | 1 | 1 | 1 | `ne_comm.propext` |
    | `B/Std.TreeMap.inter_equiv_empty_comm/14` | 2 | 1 | 1 | `Bool.eq_iff_iff.propext_symm` |
    | `B/Std.DHashMap.getKey?_eq_some_getKeyD/3` | 2 | 1 | 1 | `Std.DHashMap.contains_iff_mem.propext_symm` |
    | `B/String.Slice.Pos.next_eq_iff/21` | 3 | 3 | 3 | `String.Slice.Pos.next_le_iff_lt.propext(fun a0@g9 => h(a0@g9))` |
    | `B/UInt64.lt_add_one/7` | 1 | 1 | 1 | `UInt64.eq_iff_toBitVec_eq.propext` |
    | `B/UInt64.toUInt8_le/11` | 1 | 1 | 1 | `UInt64.le_iff_toNat_le.propext` |
    | `B/Std.TreeMap.inter_equiv_empty_comm/13` | 2 | 1 | 1 | `Bool.eq_iff_iff.propext_symm` |

    The three N = 2 goals of 8a use the `R = L` path, as predicted.
- **Surprising.**
  - The count agrees per spec, not only in total, although 8a built its equations from the raw types with
    `forallTelescope` (at most 6 split steps deep) and the compiler splits the preprocessed types without a depth
    limit: no constant of these specs has an `↔` that preprocessing hides or exposes, or one deeper than 6 steps.
  - Only one of the 200 goals has a local `↔` hypothesis.
  - The `String.Slice` proof's `propext` path keeps its constant's premise (the `fun a0@g9 => h(a0@g9)` child): the
    `propext` paths of a conditional `↔` lemma are conditional equations.
- **Spec and plan.** M9_PLAN 2.1's "`(iffEq := true)` in the tactic call" needed new syntax: the tactic took only
  `(nodes := N)`. The two arguments are in a fixed order. Nothing else in 2.1 or 2.2 was wrong for 4.36.
- **`SolveBySat/` changes** are only those above; with `iffEq` off every forest, CNF and proof is milestone 8's.
- **Regression (end of 9a-1):** `Test/run_all.sh` exit 0 at `4400e87` (`eval/m9a1/run_all_end.log`, 146 min; the
  start record at `c3086d1` took 140 min): M0 902/902, M1 26/26, M4 7/7, M5 13/13, `countOnly` 44/44, M8 diagnostics
  10/10, 41/41 and 91/91; M2, M3, M4Lean, M5Lean, M7Lean, M8Probe, M8C1Lean and M9Lean pass; the differentials with
  `m8off`, `r1`, `r1r2` (M1 20/20, M5 10/10 each) have 0 mismatches; the exactness self-tests 13/13 and 10/10; the
  off-switch gives 54/54 DIMACS identical to `eval/m8b/dimacs_md5.txt` with every milestone 9 option off; the Lean
  suite (with M9Lean) passes in the three settings with the model check; the Lean suite passes with `iffEq` off and
  on, with the model check and the same decoded proofs per file. The 8a checks pass (`eval/m9a1/CHECKS.md`).

### 9a-2: equality rules made per use (M9_PLAN 3, amendment 6.1; 28 November 2026)

- **Start.** `m9` at `ace4171`, pulled (up to date). `M9_PLAN.md` with amendment 6.1 and the new status line, md5
  `94b611dae7e1…` as required (`aa3cec0`). `lake build` succeeds; machine checks as in 9a-1 (cgroup memory controller
  delegated, `vm.overcommit_memory = 1`, `systemd-run --user`, CaDiCaL 2.1.2, 7.7 GB RAM, 8 cores). Nothing changed
  since 9a-1's end record (`eval/m9a1/run_all_end.log`, at `4400e87`), which serves as the start record.
- **M9_DESIGN.md** is in the claude.ai project, not on this machine: the build follows M9_PLAN 3 and 6.1, which
  restate its 6.4 and 6.5. Where they leave something open, the choice made is recorded below.

#### What is built (`998ae1e`)

- **Options.** `CompileOptions.rewrite` (default false), `eqTrans` (default true, read only with `rewrite`),
  `rewriteSymbols : Option (Array Name)` (default `none`: automatic). Tactic options `solve_by_sat.rewrite`,
  `solve_by_sat.eqTrans`, `solve_by_sat.rewriteSymbols` (a comma list of constants; empty: automatic). Call
  arguments after `(iffEq := b)`, in a fixed order: `(rewrite := b) (eqTrans := b) (rewriteSymbols := [c₁, …])`
  (each `atomic`, as `(nodes := N)` is, so any subset parses; `(iffEq := b)` is now `atomic` too, which changes no
  existing call). Testing-only options: `rewriteIneligibleMutant`, `rewriteContextMutant`, `rewriteLiberal`.
- **Where the code is.** The pure part, the selection and the clause shapes, is `SolveBySat.Rules` at the end of
  `Forest.lean` (with `Forest.extend`, which appends clauses to a flattened forest). The compiler's part is `addRules`
  in `Compile.lean`; the decoder's is the `.rule k` origin in `Decode.lean`. No module was added (SPEC 3's layout).
  8a's eligibility function moved from `Test/M8Rules.lean` to `SolveBySat.rewriteEligible`, unchanged; `M8.eligible`
  calls it.
- **Definitions as built.**
  - *Term positions* of a rigid node (`Compile.computeSig`, per symbol and number of arguments; an `app` node per
    head eigenvariable): the binders of the symbol's type, read without reduction as in 8a (`forallTelescope`), that
    8a's `eligible` accepts and that the result type does not mention (amendment 4.1 decision 3). A symbol whose type
    ends in a sort other than `Prop` or in a proposition has none (8a's `symKind?`). Positions past the type's
    binders (an over-applied symbol) are not term positions. Numbered as in 8a (6.1, clarification 3): the template
    index less the symbol's universe levels (constants) or less the head (`app`).
  - *Context* of a node: every template argument that is not a term position (levels, types, instances, proofs,
    arguments the result type mentions, an `app` node's head).
  - *Rows*: a context with no variables is `ground`; one whose variables are all eigenvariables of the root is
    `root` (the rule is a clause local to the root, `localOf = some 0`, usable at every node); one whose variables
    all belong to one clause of H (clause and level variables) is `H` (the rule is global and polymorphic in fresh
    copies of them, with the closure of their types). Any other context (an eigenvariable of another goal position,
    a local hypothesis's clause variable, a mix) fits no row and gives no rule (counted, `spine_nodes_no_row`).
  - *Per use* (M9_DESIGN 6.4): a rule's key is (kind, row, the node with its term positions blanked, position), the
    `H` row's variables renamed in order of first occurrence; contexts are compared after `Level.normalize` (the
    templates are built from preprocessed expressions).
  - *Kinds*: at the root of a target atom, a **substitution** `a = b → P(…b…) → P(…a…)`; at every node below,
    a **congruence** `a = b → f(…a…) = f(…b…)` (also for a `Prop`-valued node, such as an `Eq` or an `LE.le` inside
    a term: an equation at `Prop`). The other term positions are quantified (`x_j`), the context fixed.
  - *Strict selection* (M9_DESIGN 6.5). Sources: every clause that is not built in and not a data clause whose head
    is an `Eq` atom (H, local hypotheses, `propext` paths). Source symbols: the symbols of the sources' rigid sides;
    **an eigenvariable is rigid** (`eig:<name>`; it is fixed in the proof), a clause variable is not. (With
    eigenvariables left out, the root test of 3.2, whose only source is `h : x = y`, gets no rule.) Terms of interest:
    every target atom that is not a data position (from the atom itself) and each source's two sides. On each, the
    path from its root down to every rigid occurrence of a source symbol (the occurrence itself excluded) is a spine;
    every node on it gets a rule at the position leading down; a spine that passes a non-term position (a type, an
    instance, a binder, a projection) gives none (counted, `spines_broken`). Rules are deduplicated by key, in order
    of first occurrence. `rewriteSymbols` replaces the source symbols only.
  - *The liberal variant* (counted): every term position of every node of every atom (non-data targets and the heads
    of non-built-in, non-data clauses), as above. Its extra rules are the liberal keys that are not strict; only
    substitution and congruence keys are counted (the core it would add follows from rules that are not built).
  - *The equality core* (6.1, clarification 1): after the rules are compiled, one `refl`, `symm` and (with
    `eqTrans`) `trans` per (level, type) of every `Eq` atom that is a target (rule premises included), a source's
    head, or a congruence rule's head, keyed and rowed like the rules. A kind is left out if H has the constant
    (`Eq.refl`, `Eq.symm`, `Eq.trans`). (So H's polymorphic `Eq.symm`, whose head is an `Eq` atom over H variables,
    is a source and gives a `refl` and `trans` in the `H` row: tested in M9Lean.)
  - *Names*: `rw.<symbol>.<kind>.<8a position>@<row>#<index>`, `rw.Eq.<kind>@<row>#<index>`.
- **Construction** (`addRules`). The compiler records, with `rewrite` on, every rigid node of every atom with its
  local context, and the term positions of each symbol (`CState.nodes`, `sigs`); nothing is recorded with it off.
  After the forest is compiled, `Rules.select` runs on it, and for each selected rule:
  - the statement `∀ ctx a b xs, a = b → …` and the proof (`congrArg`, and `Eq.mpr` of it for a substitution;
    `Eq.refl`, `Eq.symm`, `Eq.trans` for the core; all checked against 4.36) are built in the occurrence's local
    context; the position's type is the symbol's binder type there (`instantiateForall`, preprocessed);
  - **the static motive check**: the motive `fun y => f(…y…)`, with the other term positions as placeholders, and
    the proof are type-checked (`Meta.check`) and the proof's type must be the statement; on failure the rule is
    dropped with a note ("dropped by the static motive check");
  - the statement is compiled as a clause, global or local to the root (`compileClauseAlong`, origin `.rule k`); a
    statement that cannot be compiled is dropped with a note;
  - **the shape check**: the compiled clause's head and premise targets must equal `Rules.mkRule`'s (or
    `mkCore`'s) up to a renaming of variables, with the same locality, or the compiler stops with an internal error
    (a bug, not an outcome). It found one bug while building (below).
  No declaration is added. With `rewrite` off the forest, CNF and proof are milestone 8's (54/54 below).
- **Decoder.** A `.rule k` node applies the stored proof (at fresh level metavariables; for a rule local to the
  root, applied to the root node's free variables) with the stored statement. Two additions, both for rule nodes
  only: (1) before `isDefEq`, the head is matched against the target syntactically, application by application
  (`synMatch`): `isDefEq` solved `Nat.succ ?a =?= Nat.succ (a + 0)` by `?a := a` (Nat offset arithmetic), a
  defeq but different assignment, after which the child `Nat.add_zero` no longer fitted `a = a` (the first test of a
  congruence failed with "decoder failed on a satisfiable CNF"); (2) the proof's type must be the clause's statement,
  or the node fails (the context mutation's catch, below).
- **`verbose`** prints "rewrite: K rules (subst: ground n, …; congr: …)" and one line per rule (its clause), only
  when K > 0; dropped rules are reported among the notes.
- **The harness.** `rewrite` and `noEqTrans` in `SOLVE_BY_SAT_EVAL_FLAGS` (the harness's default stays off).
  Constants are accepted with `rewrite` off (a rule never rejects a constant; the whole is compiled with it). A run
  records the rules made by kind and row (`rules`), the liberal extras, the rules dropped, the sources and symbols,
  and, when proved, `rules_used` and `rules_used_by`. An internal error of the rules is a stop (exit 3). New:
  `eval_run rules9a` (the rules per spec, strict and liberal) and `sizes9a` (3.3's counts); `eval_run diag` takes the
  settings `rw` and `rwnt`, and M8Diag's M3 is split by whether a pair involves a rule's object (only when asked,
  so milestone 8's outputs are unchanged).

#### Tests (M9_PLAN 3.2, 6.1 clarification 4)

- **Off-switch**: `Test/m8c1_offswitch.sh` with every milestone 9 option off: 54/54 DIMACS byte-identical
  (`eval/m9a2/offswitch.log`).
- **`Test/M9Lean.lean`** (9a-2 section): each test proved at its least N, N − 1 failing, `#print` guarding the term,
  and failing with "no proof with at most 8 nodes" when `rewrite` is off:
  - `Q (¬ a ≤ b) → Q (b < a)` with `iffEq` and `rewrite`: N = 3, `Eq.mpr (congrArg Q …)` of `Nat.not_le`'s `R = L`
    path; the substitution is at an `app` atom (`Q` an eigenvariable, 6.1 clarification 2), local to the root;
  - `Nat.succ (a + 0) = Nat.succ a` from `Nat.add_zero`: N = 2, `congrArg Nat.succ`;
  - the chain `f a = f c` from `a = b`, `b = c` (`f : Nat → Int`): N = 4 with `Eq.trans` at `Nat`; with
    `eqTrans := false` no proof at N = 4 (at N = 5 one exists: the substitution rule of `Eq` at `Int`, made for the
    target, chains two congruences). **An `Eq` substitution rule at type τ is `Eq.trans` at τ**, so the chain that
    needs `Eq.trans` must need it at a type where the target makes no `Eq` rule: hence `Nat → Int`;
  - `∀ {α} [Add α] (x y : α), x = y → x + x = y + x`: N = 2, the congruence of `HAdd.hAdd` at position 4 over the
    root's `α` and instance, a clause local to the root;
  - `P a` from `a = b` and `P b` (an `app` atom, 6.1 clarification 2): N = 3;
  - the option form, `(rewrite := false)` overriding the option, the defaults, the `verbose` report (and no line
    when there is no rule), H's `Eq.symm` left as it is.
- **The static check**. As built, a rule at a term position always has a type-correct motive: the positions whose
  replacement breaks typing (a later binder or the result depends on them) are exactly those eligibility excludes.
  So no natural input makes the motive check fail. The test of "a rule the static check drops" is a rule whose
  statement cannot be compiled: the substitution at a position of `And` (its premise `b ∧ x0` has clause-variable
  components, SPEC 4.5), dropped with a note. **For the owner** (below).
- **Mutation checks** (M9_PLAN 3.2):
  - *Ineligible positions* (`rewriteIneligibleMutant`; with `rewriteSymbols := [Nat]`, `Nat` occurs at type
    positions): the rules at type positions (`Eq`'s 0, `HAdd.hAdd`'s 0, 1, 2, `instHAdd`'s 0, `OfNat.ofNat`'s 0) are
    all dropped by the static motive check ("Application type mismatch"). The rule at `HAdd.hAdd`'s position 3 (the
    instance) is **kept**: replacing an instance by another of the same type is type-correct; only eligibility
    excludes instance positions. **For the owner** (below).
  - *Wrong context* (`rewriteContextMutant`: a rule's proof taken from a rule of the same kind, symbol and position
    in another context, after the static check): the congruence of `HAdd.hAdd` at `α` gets the proof made at `Nat`;
    the decoder's check (2) stops it ("the proof of the rule … does not prove its statement"); no proof. Without that
    check the mismatch reaches `Meta.check` / the kernel, after a long `isDefEq` (a heartbeat timeout in the first
    version of the test).
  - *Selection dropped* (`rewriteLiberal`): below, in the Lean suite and the differentials.
- **Differentials** (`Test/M9Diff.lean`, `test_m9diff 600 4`, in `run_all.sh`): random forests with equation
  sources (global and local), `g(κ, ·)`/`Q(κ, ·)` with κ a constant, a root eigenvariable or an H clause variable
  (so all three rows occur), an `app` atom, and the rules made by `Rules.select`, `mkRule`, `selectCore`, `mkCore`
  (a fixed typing oracle), appended with `Forest.extend`; encoder against `Reference` at N = 1 to 5: 600 forests
  (593 with rules, 4,902 rules), 3,000 comparisons, 773 provable, **430 proofs use a generated rule, 0 mismatches**.
  Selection dropped (200 forests): 1,000 comparisons, **0 proofs lost**, 12 gained, 0 mismatches
  (`eval/m9a2/diff.log`). `Forest.extend` also lists a local clause in its goal position's `hyps`, which
  `Reference` reads (the encoder reads `localOf`); the compiler does not, so skeletons render as before.
- **The Lean suite** (`Test/m9a2_lean.sh`, in `run_all.sh`, with the model check): `off` (rewrite and iffEq off),
  `on` (both on), `liberal` (both on, selection dropped); `Test/m9a2_classify.py` classifies each guard that
  differs. `off`: all 8 files pass unchanged. `on`: 1 file unchanged, 7 differ, 16 guards differ in messages only (the `verbose` rule lines, CNF sizes), 4 expected failures became proofs, **0 proofs lost, 0 new decoder or internal errors, 0 unguarded errors**. `liberal`: 8 files differ, 52 guards in messages only, 6 expected failures became proofs, 0 lost, 0 bug, 0 unguarded. Decoded proofs per file are never fewer (M2: off 6, on 10, liberal 10; the others equal) (`eval/m9a2/lean_suite.log`, `lean_classify.log`).
  - **Expected failures that became proofs** (recorded; expectations unchanged; for the owner): M2's two
    `(1 : Nat) = 1` tests (lines 102 and 117: `rw.Eq.refl@ground` in one node, where the hypothesis gives no clause);
    M7Lean's R2a and R2b at N = 3 (lines 126 and 134: `Nat.succ_ne_self x (Eq.symm a)` through the `symm` rule at
    `Nat`, where milestone 7 needed `Ne.symm` and 4 nodes).

#### The 11 proofs of 8a (M9_PLAN 3.2)

- Milestone 7's spec of each (`eval/m9a2/specs_11.jsonl`, `Test/m9a2_setup.py`; 8a's rules checked against
  `probe_extra_used`), `iffEq` and `rewrite` on (`eval_run rules9a` → `eval/m9a2/rules_11.jsonl`).
- **14 of the 17 rules** (kind, symbol, 8a position) the 11 proofs used have a strict rule of the same kind, symbol and
  position. The 3 that do not, in 2 proofs, have the same reason: **the equation used has a variable on the side that
  matches**, so no source symbol occurs where the rule is needed:
  - `A/Int.le_of_add_le_add_left` (`LE.le` substitution at 2 and 3): 8a rewrote `b ≤ c` with
    `Eq.symm (Int.neg_add_cancel_left)`, i.e. `b` into `-a + (a + b)`; the equation's sides are `-a + (a + b)`
    (symbol `HAdd.hAdd`, which the target does not contain) and the clause variable `b`;
  - `B/Option.choice_eq_some/9` (`Option.some` congruence at 1): 8a used `Subsingleton.elim : a = b`, both sides
    clause variables.
  Both are liberal candidates.
- **The runs** at 8a's N (`eval/m9a2/runs11/`, the N loop 1 to 8a's N, milestone 7's limits, R1 and R2 on):
  **9 of 11 proved at 8a's N**, each using generated rules; the two above have no proof ≤ their 8a N.

#### Deviations, and points for the owner

1. **The static motive check never fails on a natural rule** (3.1, 3.2 "one where the static motive check drops a
   rule"). With 8a's eligibility, a rule at a term position always has a type-correct motive. The positions where
   replacing the argument breaks typing are those that a later binder or the result type mentions, and eligibility
   excludes exactly those. The check is built and runs on every rule, and every corpus rule passes it (3.3 below).
   The Lean test of a drop is therefore the closest one that exists: a rule whose *statement* cannot be compiled
   (substitution at an `And` position), dropped with a note. The motive check itself is tested by the mutation.
2. **Instance positions** (3.2, the ineligible-position mutation). The motive check catches rules at type positions
   and dependent positions. It cannot catch a rule at an instance position: replacing an instance by another term of
   the same class type is type-correct, so the rule is sound, and only eligibility excludes it. The test guards both
   facts. The closest check to "must be caught by the static motive check" is "a rule at a position excluded for a
   typing reason (a type, or a position another binder or the result mentions) must be caught", and that is what
   passes.
3. **The wrong-context mutation is caught by the decoder**, by its new check that a rule's proof proves the clause
   it was compiled from. The plan names the kernel or a differential mismatch. The differentials cannot see a
   context error, because their forests have no proofs. Without the new check, the mismatch reaches `Meta.check` and
   the kernel only after a long `isDefEq`.
4. **Eigenvariables count as source symbols.** They are rigid, so the root-row test of 3.2 can get a rule. This
   makes the strict selection larger than one that takes constants only.
5. **Kinds by place.** The plan says "substitution and congruence". As built, a target atom's own symbol gets
   substitution and every node below it gets congruence, including `Prop`-valued nodes (an `Eq` or `LE.le` inside a
   term gives an equation at `Prop`). A substitution rule of `Eq` at type τ is `Eq.trans` at τ, so `eqTrans := false`
   removes transitivity only at types where no target makes an `Eq` rule. The chain test was chosen so that the
   chain needs `Eq.trans` at such a type.
6. **The measurement's settings** (3.3, 6.1 clarification 5). `none` recounts all 400 points (with 8a's rules as
   lemmas, and without rules). `rw` and `rwnt` are measured on each goal's point without rules (milestone 7's H),
   since 8a's rules and 9a-2's rules are alternatives. The comparison "against 8a's rules" pairs each goal's `rw` count
   with 8c-1's count for the same goal with 8a's rules.
7. **The liberal count** covers substitution and congruence keys only (3.3, "the number of rules the liberal variant
   would generate"). The core it would add depends on rules that are not built.
8. **The decoder's syntactic match for rule nodes** (`synMatch`) is new decoder behaviour. It applies only to `.rule`
   nodes, so with `rewrite` off nothing changes.
9. **The tests whose expected failure becomes a proof** (with `rewrite` on: M2 102 and 117, M7Lean 126 and 134; with
   selection dropped also M9Lean 345 and 383). Their expectations are unchanged, as instructed.
10. **M9_DESIGN.md** was not available here (point 4 and point 5 may differ from its wording).

#### The measurement (M9_PLAN 3.3, 6.1 clarification 5; `eval/m9a2/RULES.md`)

- Pilot and projection: `eval/m9a2/pilot/PROJECTION.md` (about 10 h, under the 24 h bound, so no reduction was
  proposed). Run detached (`Test/m9a2_full.sh`, `eval/m9a2/full_driver.log`), `STATUS.md` pushed as it went. Wall time:
  sizes N = 5 0.79 h, N = 10 5.36 h, then the diagnostics `rw` and `rwnt` at N = 5. No crash, memout or stop.
- **Consistency:** the recount with `rewrite` off equals 8c-1's r1r2 counts (clauses, variables, every family, early
  exit) at **400 of 400 points**, at N = 5 and at N = 10.
- Pooled clauses over the 200 goals (N = 5 / N = 10): no rules 233 M / 1,886 M; 8a's rules as lemmas 1,199 M / 8,784 M;
  `rw` 1,039 M / 7,757 M (0.867 / 0.883 of 8a's); `rwnt` 910 M / 6,775 M (0.759 / 0.771). Per goal, the median ratio to
  8a's rules is 0.43 / 0.38 (`rw`) and 0.37 / 0.33 (`rwnt`); 151 / 153 (`rw`) and 155 / 157 (`rwnt`) of 200 goals are
  smaller than with 8a's rules. Against no rules, `rw` is 4.46 / 4.11 times larger pooled (median per goal 4.62 / 4.80).
- Families: with `rw`, groundness (8) falls from 39.4 % of the clauses (8a's rules) to 23.3 % at N = 5, and
  decomposition (5) rises from 57.7 % to 73.6 %. Early exits: 13 points without rules, 1 with 8a's rules, 1 with `rw`.
- Rules made (`rw`): 2,352 over 200 goals (median 11 per goal); substitution 410, congruence 537, refl 553, symm 515,
  trans 337; rows ground 1,499, root 344, H 509. `rwnt` has 2,015 (no trans). The liberal variant would add 2,900
  substitution and congruence rules (median 12 per goal). 41 rules dropped at 23 goals, **0 by the static motive
  check**, 41 because the statement could not be compiled (a clause variable as head symbol: 40; not first order: 1).
  265 spines pass a non-term position; 0 spine nodes have a context that fits no row.
- Level-symbol share of decomposition (M3, N = 5, 187 goals): no rules 11.7 %, 8a's rules 38.3 %, `rw` 18.6 %, `rwnt`
  16.6 %; pairs that involve a rule's object are 60.4 % (`rw`) and 55.5 % (`rwnt`) of the decomposition clauses, of
  which level pairs 14.3 % and 11.8 %. The M3 recount equals the encoder in every setting.
- `report.py` writes `RULES.md` from the data files only (it stops with a message naming the missing file if one is
  absent); it regenerates byte-identically, twice and under `PYTHONHASHSEED` 1 and 12345 (md5 `3a647fe39ad7…`).

#### Surprising

- **`isDefEq` solves rule premises by offset arithmetic.** On `Nat.succ (a + 0) = Nat.succ a` the decoder's `isDefEq`
  assigned the rule's metavariable through `Nat` literal/offset unification, so the instantiated proof did not match the
  clause. Hence `synMatch` before `isDefEq` for rule nodes (deviation 8).
- **The shape check found a compiler bug at once.** The rule statements were first compiled after the atom's level
  map had been restored, so level parameters became constants; `Rules.mkRule` disagreed and M7Lean stopped with the
  internal error. Fixed by recording each atom's level map with its location.
- **A substitution rule of `Eq` is transitivity** at that type, so `eqTrans := false` removes fewer rules than
  expected (deviation 5): `rwnt` has 337 fewer rules than `rw`, but its CNF is 12 % smaller than `rw`'s.
- **Rules make the CNF larger than no rules, and smaller than 8a's rules**: 4.5 times the clauses of milestone 7's H
  at N = 5, 0.87 times those of 8a's rules (pooled; median per goal 0.43). The growth is in decomposition, not in
  groundness, unlike 8a's rules.
- **The first context-mutation test hit a heartbeat timeout**, because its goal's CNF had 1.7 M clauses; the decoder
  check that a rule's proof proves its clause now catches it at once (deviation 3).

- **Regression (end of 9a-2):** `Test/run_all.sh` exit 0 at `699e14b` (`eval/m9a2/run_all_end.log`, 242 min; the start
  record is 9a-1's end record at `4400e87`, 146 min; the difference is the new 9a-2 tests): M0 902/902, M1 26/26, M4 7/7,
  M5 13/13, `countOnly` 44/44, M8 diagnostics 10/10, 41/41 and 91/91; the differentials with `m8off`, `r1`, `r1r2` (M1
  20/20, M5 10/10 each) have 0 mismatches; the exactness self-tests 13/13 and 10/10; the off-switch gives 54/54 DIMACS
  identical to `eval/m8b/dimacs_md5.txt`; the Lean suite passes in the three settings and with `iffEq` off and on, with
  the model check; the differentials with rules have 0 mismatches (3,000 comparisons, 430 proofs using a rule) and
  selection dropped loses no proof; the Lean suite with `rewrite` off passes and with `rewrite` on and selection dropped
  has 0 proofs lost, 0 new decoder or internal errors and 0 unguarded errors (4 and 6 expected failures became proofs,
  recorded above).

### 9a-3: evaluation (M9_PLAN 4, amendment 6.2; 28 November 2026)

#### Start

- `git pull` on `m9` (nothing new); `lake build` and the harness executables rebuilt; the machine checks of CLAUDE.md
  pass (cgroup v2 with the memory controller delegated, `vm.overcommit_memory = 1`, 7 GB RAM, 8 CPUs). No file of
  `SolveBySat/`, `Test/` or `lakefile.toml` changed since 9a-2's end record (`eval/m9a2/run_all_end.log`, at `699e14b`),
  which serves as the start record.
- `M9_PLAN.md`: amendment 6.2 and the new status line, md5 `c201768016958081fabe570d1bf30e71` as given (`58f98f4`).
- `M9_DESIGN.md` at the root, md5 `b5b51b883c318f4a955dda8f75a04dbf` as given (`5357a81`).

#### M9_DESIGN.md against what 9a-1 and 9a-2 built

Read in full. Beyond the deviations accepted in 6.2, decision 1, what is built differs from the note in two
places (the code is unchanged, as instructed):

1. **Who builds a rule's proof term** (6.2: "the decoder builds each proof term directly, with `congrArg`, `Eq.mpr`
   and `propext`"). For a rule of 9a-2 the compiler (`addRules`) builds the proof once, with `congrArg` and `Eq.mpr`
   (or `Eq.refl`/`Eq.symm`/`Eq.trans` for the core), checks it statically, and stores it with the rule
   (`RuleInfo.proof`); the decoder applies the stored term to the node's arguments. The terms are those the note
   describes, and no declaration is generated. The `propext` paths of 9a-1 are built by the decoder from their
   recipes, as the note says.
2. **`verbose` gives no reason per rule** (6.2: "`verbose` lists the rules generated and the reason for each"). It
   lists every rule with its name (symbol, kind, 8a position, row) and its clause, and the counts by kind and row, but
   not the source or spine that selected it.

Also as built, consistent with the note but more specific than it: the equality core (6.4, "`Eq.refl`, `Eq.symm` and
`Eq.trans` as built-in clauses") is made per use too, one per (level, type) of an `Eq` atom of a target, a source head
or a congruence head, in the row of that occurrence.

#### Inputs, sample and specs (M9_PLAN 4.1, 4.2)

- `eval/m9a3/inputs/` holds byte copies of the inputs, one file per tag and path (`m8-data__m8a__specs.jsonl` is
  `m8-data:eval/m8a/specs.jsonl`), with md5 sums in `eval/m9a3/inputs.md5`. The pinned ones match:
  `population.jsonl` `69230cf4…`, milestone 7's `final/results.jsonl` `944cc58e…`. Added to the list of the prompt:
  `m8-data:eval/m8c1/sizes_N5/results.jsonl` (`93f029f8…`), for group 1's sizes against 8c-1's.
- `Test/m9a3_setup.py` writes `sample.tsv`, `specs.jsonl`, `expect.jsonl` and `setup.txt`, and stops (exit 5) on any
  failed check. **The checks pass:**
  - the group populations are 846, 472 and 878;
  - `sample.tsv` has md5 `b311e0be3034d3e1f139135cebbb9c76`, and its first keys are as given.
- Group 3's population: 976 main-run proofs in milestone 7, less 8a's 50 controls and 8d's 50 proved controls. Two
  goals are in both control sets, so 878 remain, as the plan says.
- **`specs.jsonl`** (md5 `df207d0b…`) has 400 specs: group 1 in 8a's spec order, then the sample. Each is milestone
  7's spec of the goal (`m7-data:eval/specs_full.jsonl`) with `baselines` false and a `group` field, which the harness
  ignores.
- **Group 1's 8c-1 proofs:** 71, of which **48 have an empty `probe_extra_used`**, as your count says. These are 48 of
  8a's 50 controls; no rewriting goal is among them. The other 23 used the probe's rules, and are the list of 4.4.

#### Harness (9a-3)

- **`eval_run`:** a proof's record also has `propext_used`, its nodes on an `iffEq` path, and `propext_used_by`
  (`H` / `local`). Both are written when `rewrite` or `iffEq` is on. Nothing else in `eval_run` changed, and
  `SolveBySat/` is unchanged.
- **The stop rules of 4.4** are in `Test/eval_driver.py`, active when `SOLVE_BY_SAT_EVAL_M9A3=eval/m9a3/expect.jsonl`
  is set:
  - `m9a3_stop` checks every new result while the shard runs, and also the crash records the driver writes;
  - on a stop it kills the shard, drops the unfinished marker (that goal reruns on resume), records the stop in
    `driver.jsonl` and exits with **10**;
  - a decoder failure also stops through the shard's exit 3.
- **The lost-proof rule, as built,** is stricter than "the run ends within every limit without a proof at or below
  its earlier N". It fires on any certificate that there is no proof at or below the earlier N `Ne`:
  - UNSAT or the early exit at some N ≥ `Ne`, even if a timeout follows;
  - no proof up to Nmax;
  - a proof only above `Ne`;
  - a crash record whose run passed `Ne` (`last_N > Ne`).

  A run that hits a limit before `Ne` is not a stop. Adding clauses cannot remove a proof, so each of these cases
  contradicts the earlier proof. A run that ends at a limit after `Ne` is treated as a stop, not as a limit.
- **The exactness rule** (groups 2 and 3) is as written: a proof that has empty `rules_used` and `propext_used` = 0, at
  an N in milestone 7's UNSAT set. That set is read as 8d's `reference_of` reads it: the UNSAT rows, plus every N below
  `last_N` for a crash or a timeout without rows.
- **The test** is `Test/m9a3_stopcheck.sh`, in `run_all.sh`:
  - `eval_driver.py m9a3-selftest` runs 19 hand-made cases: a decoder failure; five lost-proof cases; two exactness
    cases; a goal missing from the expectations; and ten agreements, including a group 1 goal with the probe's rules
    that is not proved, which is listed and is not a stop;
  - one real run through the driver, with a control goal proved at N = 2: it exits 0 with its true expectation, and
    exits 10 with a hand-made expectation that says the earlier proof is at N = 1.
- **`Test/m9a3_run.py`:**
  - `runs pilot|full` calls the driver with `SOLVE_BY_SAT_EVAL_FLAGS=nodeBounds,exclusivePairs,iffEq,rewrite`
    (`eqTrans` at its default, on), the expectations, and the driver's defaults, which are milestone 7's limits:
    solver 20 s, N loop 120 s, watchdog 300 s, a 2.5 GB cap, shards of 50, one at a time, N from 1 to 10;
  - `sizes` runs `eval_run sizes9a` in setting `rw`, at N = 5 and at each run's last N: the proof's N, 10 for no
    proof, the last N attempted for a timeout or memout, and `last_N` for a crash. It runs after the runs, in its
    own capped processes (chunks of 20 runs of the same N, one process at a time, as in 9a-2), and a killed process
    is recorded as `memout` or `crash`;
  - `rules` runs `eval_run rules9a` (the strict rules with kind, symbol, 8a position and row, plus the liberal keys)
    for the explanations of 4.4;
  - `Test/m9a3_full.sh` runs all of it detached and publishes `eval/m9a3` (`STATUS.md` included) after every shard
    and chunk.

#### Pilot and projection (M9_PLAN 4.5)

- The pilot: the first 10 specs of group 1 and the top 5 of each fresh group, 25 runs in 552 s, then their sizes in
  179 s. No stop. Outcomes: proved 10, timeout 6, crash (OOM) 5, no proof ≤ 10 4.
- Projection (`eval/m9a3/pilot/PROJECTION.md`): 7.34 h of runs and 0.79 h of sizes, **8.1 h**, under the bound of about
  24 h, so the full run started without a reduction (`setsid nohup Test/m9a3_full.sh`).
- **The pilot's runs count.** Their header has code `1b92fad`, not dirty. Between the pilot and the full run only
  `Test/m9a3_run.py` (the `rules` command) and `Test/m9a3_full.sh` changed; `eval_run` and `eval_driver.py` did not.
  The full run resumed past the pilot's 25 runs.

#### Results (`eval/m9a3/EVAL9A.md`)

- **The full run**: 400 of 400 runs, 2.53 h of driver time over 2 sessions (pilot and full), then the sizes (N = 5:
  1,527 s; last N: 1,245 s) and the rules (seconds). It finished at 21:37 on 28 November, with **no stop** and **no
  decoder failure**. `report.py` writes `EVAL9A.md` byte-identically twice and under `PYTHONHASHSEED` 1 and 12345 (md5
  `02bc53eb5781537e99568fb8ac339200`).
- Outcomes over the 400: proved 193, timeout 111, crash 70 (all OOM in the SAT phase), no proof ≤ 10 26.
- **Group 1** (8a's 200 specs, against 8c-1's rerun with the probe's rules as lemmas):
  - Tier B 38 proved (8c-1: 16), Tier A 7 (8c-1: 5), controls 49 (8c-1: 50).
  - Of 8c-1's 71 proofs, 68 are proved again: 65 at the same N (corrected in 9a-4) and 3 at a lower N (from 2 to 1, all through a `propext`
    path, which is part of a clause in 9a-1 and not a node of its own). One Tier B goal now times out, one Tier A goal
    has no proof ≤ 10, and one control crashes (below).
  - Clauses at N = 5, over the 200 goals: pooled 1.20 × 10⁹ in 8c-1 against 1.04 × 10⁹ in 9a-3 (ratio 0.867); per
    goal the median ratio is 0.43 [0.20, 0.95], and 151 of 200 are smaller in 9a-3.
- **Group 2** (fresh rewriting goals, all unproved in milestone 7): Tier B 41 of 100 proved (Wilson 95% [0.319,
  0.508], applied to 846: 347 [270, 430]); Tier A 8 of 50 ([0.083, 0.285], applied to 472: 76 [39, 135]). Of the 49
  proofs, 46 are of goals milestone 7 certified as "no proof ≤ 10", and 3 of goals it crashed on.
- **Group 3** (fresh controls): 50 of 50 proved, each at milestone 7's N, none using a rule.
- **Exactness**: 49 proofs (all in group 2) are at an N where milestone 7's answer was UNSAT; every one uses a
  generated rule or a `propext` path.
- **The rules in the 193 proofs** (nodes): congruence 93, substitution 24, `Eq.symm` 6, `Eq.trans` 5, `Eq.refl` 3;
  row ground 107, root 13, H 11; and 19 nodes on a `propext` path from H (none from a local hypothesis). 97 proofs
  use no rule (all controls); the most common kind sets are congruence alone (46) and `propext` alone (13).

#### Surprising

1. **The pilot overestimated the run by a factor of 3** (7.34 h projected, 2.53 h taken). The projection counted
   a crash as the 300 s watchdog; the 70 crashes of the full run are all OOM kills by the cap, after 45.7 s on average
   (at most 84.5 s). The other 330 runs took 17.6 s on average.
2. **CNFs are smaller with rules made per use than with 8a's rules as lemmas** for 151 of 200 group 1 goals at N = 5,
   although 9a-3 also has the `propext` paths and the equality core. The largest ratio is 8.1×, for a control
   (`List.modify_id/6`, proved at N = 1 in both).
3. **A control is lost to memory.** `main:B/Int8.lt_of_le_of_ne/0` (8a's control, proved at N = 8 in 8c-1) is killed
   by the cap (OOM) in the SAT phase at N = 8 after 51 s. Its CNF at N = 8 has 13.8 × 10⁶ clauses (at N = 5, 2.61 ×
   10⁶, 3.4× 8c-1's). This is not a stop: 4.4's lost-proof rule is for a run that "ends within every limit", and this
   run ended at the cap before an answer at N = 8.
4. Three goals are proved at a **lower N** than in 8c-1 (2 → 1), each through a `propext` path that 8c-1 needed as a
   separate rule node.
5. The rules that 9a-3 makes but no proof uses dominate: 3,358 strict rules over the 330 runs that compiled them
   (median 10 per run), for 131 rule nodes in proofs.

#### The list of 4.4: group 1 goals that 8c-1 proved with the probe's rules

23 goals. 21 are proved again by 9a-3, 18 at 8c-1's N and 3 at a lower N. **Two are not proved, both for
"selection"**: 9a-3 does not make a rule of the same kind, symbol and position that the 8c-1 proof used.

- `main:B/Option.choice_eq_some/9` (Tier B; 8c-1 proved at N = 3; 9a-3 timeout): 8c-1's proof used
  `_probe.Option.some.congr.«1»`, a congruence rule on argument 1 of `Option.some`. 9a-3 makes no `Option.some`
  congruence rule for this goal (`eval/m9a3/rules.jsonl`). The reason is the one 9a-2 found ("The 11 proofs of
  8a"): 8a used `Subsingleton.elim : a = b`, whose sides are both clause variables, so no source symbol occurs where
  the rule is needed. It is a liberal candidate.
- `main:A/Int.le_of_add_le_add_left` (Tier A; 8c-1 proved at N = 8; 9a-3 no proof ≤ 10): 8c-1's proof used
  `_probe.LE.le.subst.«2»` and `_probe.LE.le.subst.«3»`, substitution into either side of `≤`. 9a-3 makes neither
  (`eval/m9a3/rules.jsonl`); the `Eq.symm` the proof also used is made. The reason is the one 9a-2 found: 8a rewrote
  `b` into `-a + (a + b)` with `Eq.symm (Int.neg_add_cancel_left)`, an equation with a variable on the side that
  matches (`b`) and a symbol the target does not contain on the other. It is a liberal candidate.

No goal falls in the other classes (equality core, `propext` path, limit, context).

Regression: `Test/run_all.sh` exit 0 at `58a5d66` (milestones 0 to 9a-3, the 9a-3 stop rules included; 0 FAIL lines),
228 min (21:40 to 01:28), `eval/m9a3/run_all_end.log`.

### 9a-4: trimming that keeps every proof (M9_PLAN 6.3; 29 November 2026)

Start record: 9a-3's end record (`eval/m9a3/run_all_end.log`, `Test/run_all.sh` exit 0 at `58a5d66`). Since then
only `d9fecf7` (documents and data), so it was not rerun. Machine checks of CLAUDE.md: cgroup v2 with `memory`
delegated, `vm.overcommit_memory = 1`, 7.6 GB RAM, 8 cores, toolchain 4.36.0; `lake build` clean. M9_PLAN.md has md5
`aa4d0045…` after the 6.3 edit, and M9_DESIGN.md (the owner's revised copy) `031d5214…`.

#### The argument, checked against the encoding (written before building)

**Definitions.** Let R be a generated rule (a clause with origin `.rule`) and B another clause of the forest. B
**covers** R under σ and a bijection π of premise indices when:

1. *Shape.* σ maps the clause variables of B (term and level) to terms over R's clause frame, is the identity on every
   other variable, and gives σ(head B) = head R and σ(tgt(prem_i B)) = tgt(prem_π(i) R) for every i. The two clauses
   have the same number of premises.
2. *Determined.* Every variable of B occurs in B's head or in a premise target (a variable that occurs only in a type
   does not count).
3. *Values.* Each σ(x) is a variable of R's clause frame (a clause variable of R or, for R local to the root, a root
   eigenvariable), or a ground term. A level variable goes to a level variable or a ground level, a term variable to
   a term variable or a ground term that is term-kind (not a level, not `⟨proof⟩`, not open).
4. *Ground values occur.* A ground σ(x) occurs as a subterm of an atom (a target or a head) of a clause or goal
   position that is not a generated rule or a rule's premise: it is a candidate of 6.8 in the trimmed forest.
5. *Types.* For each term variable x of B with a known type T_B(x): σ(x) is a variable y with a known type and
   σ(T_B(x)) = T_R(y), or a ground term g whose recorded type is unknown, not closed, or equal to σ(T_B(x)). For each
   non-ground rigid position p of R's head (and of each premise target, through π) with a known type in B:
   R's type at p is known and equal to σ of B's.
6. *Plain premises.* No premise goal position of R or of B has eigenvariables or local clauses (local hypotheses or
   built-in connective rules), and neither clause has data positions.
7. *Availability.* B is not a built-in rule or a data clause, and B is global, or local to the root, or local to the
   same goal position as R.

B is a **duplicate** of R when, in addition, σ is a bijective renaming of the variables of B onto those of R.

**Why a proof using R becomes a proof using B, with the same nodes.** Take a proof (a model labelled by values,
6.11) in the untrimmed forest. At each node α that applies a removed R, apply B instead; the child that solved
premise π(i) of R now solves premise i of B. B's clause slots at α get θ_B(x) = σ(x)θ_R, where θ_R is R's
instantiation at α. Nothing else changes. Family by family:

- **Matching (6.4).** σ(head B)θ_R = (head R)θ_R = the target at α. The predicate symbols are equal because σ does
  not touch the head symbol (heads and targets are never bare variables, `Forest.check`). The kind filter holds: both
  are proof clauses.
- **Tree shape (6.2).** B has as many premises as R, so α has the same children. Only the child indices change, by π.
  `cl(α, B) ∧ y(α, β, i) ⇒ gp(β, prem_i B)`: the child now solves B's premise position, and
  tgt(prem_i B)θ_B = tgt(prem_π(i) R)θ_R, the target it already proved.
- **Links (6.6).** The parent link copies B's clause frame into the child's goal slots, so the child's target has the
  same value as before. Its own clause, clause slots and descendants are unchanged: their goal positions are premises
  of clauses below, and their frames are linked from the child's clause slots. No local clause is introduced at the
  child (condition 6: premises of R and of B have no binders or local clauses), so no introducer link starts there.
  The introducer link of B, if B is local to the root, copies the root's eigenvariable slots.
- **Context and scope (6.3, 6.7).** B global: no `u` at α. B local to the root: `u(α, 0)`, because node 0 solves the
  root and is an ancestor of every node. B local to the same goal position as R: the same introducer γ as R's. A value
  θ_B(x) is a value of R's frame or ground (condition 3), so its escape set is one R's slots had at α, or {0} (a root
  eigenvariable), or empty: the scope clauses hold at α.
- **Groundness and typing (6.8).** Each variable of B needs an active candidate with its value and the right type.
  If σ(x) = y, x takes the candidate that grounded y; if σ(x) = g ground, the ground object g, which exists in the
  trimmed forest and is a candidate (condition 4). The types agree by condition 5: the type of x at α is
  σ(T_B(x))θ_R = T_R(y)θ_R, which the original proof's typing clause made equal to the candidate's type. An unknown
  type on B's side emits no typing clause, so it can only allow more. Under the static decision (both types closed)
  the candidate is kept, because the closed types are equal.

  The swap also deactivates objects that other variables may have used as candidates: R's head objects at α, and the
  target objects of R's premise positions at the children. Every non-ground rigid position of R corresponds to a
  rigid position of B with the same symbol and the same value, because σ(x) is never a non-ground compound term
  (condition 3). So each such grounding moves to B's object at the same path (or to the child's object on B's
  premise position). The typing clause still holds there by condition 5's position part. Ground subterms of R that
  sit under a variable of B lie inside a ground σ(x), which occurs in a kept atom (condition 4), so their ground
  objects still exist.
- **Determined arguments (2.2).** Condition 2 makes σ a function of the matching, so θ_B is determined by the target
  and the children. Conditions 3 and 4 make each value a candidate.
- **Symmetry breaking (6.10).** Only the order of α's children changes. The breadth-first constraint needs the
  canonical numbering, and any tree can be renumbered breadth-first with parents before children. Renumbering changes
  no matching, link, scope or introducer fact (`u`, `anc` and `esc` are renumbered with the nodes). N is unchanged.
- **Node bounds and exclusive pairs (6.10.1, 6.10.2).** Both are computed on the trimmed forest and hold in every
  model of its structural clauses, which include the new proof. The early exit fires only when s(root) > N in the
  trimmed forest, and the new proof has N nodes. Pair, candidate and frame pruning are exact for any forest.

B is kept, because a rule is never removed in favour of a clause that is itself removed. So one pass over the nodes
leaves a proof that uses only kept clauses. It has the same N and is in the trimmed forest's class. The decoder needs
no change: it decodes whichever clause the model applies, B's recipe (or B's stored rule proof).

**Cases left out, and why.**

- σ(x) a non-ground compound term (for example a context variable of an `H`-row rule mapped to `List α` with α a root
  eigenvariable). θ_B(x) would need a candidate with that compound value. The objects with that value at α are R's
  own (inactive under B), or lie under a goal slot, which is not a candidate. The argument gives none, so such an R is
  not removed.
- A premise of R or B with binders or local clauses, including the built-in rule of a connective target (`∧`, `∨`,
  `↔`, `∃`, `True`). The child may have used R's premise's built-in rule, which B's premise does not have if its
  target is less specific. Not removed, even for an exact duplicate, to keep the rule simple.
- Data positions on R or B: the optional data children would need their own correspondence. Not removed.
- Types that cannot be checked (condition 5 with R's type unknown and B's known), and ground values that occur only
  in rules (condition 4). Not removed.

Each rule that matches some clause under condition 1 but fails another condition is recorded with the first condition
it fails (`trim_skipped`).

**Process.** The rules are taken in clause order. For each rule R that has not been pinned, the first coverer found is
used: first a duplicate, then a covering clause, each searched first among the clauses that are not rules, then among
the rules, in clause order, skipping removed ones. R is then removed, and its coverer is **pinned** (never removed
later). A pinned clause is kept, so no removed rule is covered by a removed clause. The first example of 6.3 is the
substitution rule of `Eq` at 8a position 1, `a = b → b = c → a = c` with premises in that order. It is removed as a
duplicate of `Eq.trans` at the same type, a later rule, which is then pinned.

#### Implementation

- **`SolveBySat.Rules` (end of `Forest.lean`).** `trim F isRule` is pure and works on a compiled forest. It returns
  the rules removed (`Trimmed`: clause, coverer, reason, premise permutation) and the shape matches that failed a
  later condition (`skipped`, with the first condition that failed). `matchInst` is the one-way match of condition 1,
  and `trimCheck` checks conditions 2 to 7 on a match. `coveredAtAll` asks whether some clause covers a rule at all,
  ignoring the order and the pins; it is used by the mutation check. `Forest.dropClauses` removes clauses together
  with their premise and data goal positions and their local clauses (recursively), renumbers what remains, and
  filters `varTypes`, `levelVars` and `groundTypes` to what is left. The last of these keeps the ground subterms of
  kept atoms and values. With nothing to drop it returns the forest unchanged.
- **Compiler.** `CompileOptions.rewriteTrim` (option `solve_by_sat.rewriteTrim`) acts only with `rewrite`. After
  `addRules`, `applyTrim` builds the forest, runs `Rules.trim` and `dropClauses`, and remaps everything the compiler
  keeps by clause or goal id: `rules`, origins `.rule k`, `goalInfo`, `clauseInfo`, `varTypes`, `levelVars` and
  `groundOrder`. `RuleStats.trimmed` and `trimSkipped` record what it did. The encoder and the decoder are unchanged.
- **Tactic.** With `verbose`, a line "rewrite: k rules left out (duplicate d, covered c)" follows the rule list, with
  one line per rule removed: "name: reason, by coverer". The count line above it counts the rules kept.
  `rewriteLiberal` (option `solve_by_sat.rewriteLiberal`, or `(rewriteLiberal := true)` last in the call) is now a
  documented user option, off by default. Its doc comment states the trade-off: more rules, so possibly more proofs,
  and larger CNFs.
- **Harness.** `rewriteTrim` in `SOLVE_BY_SAT_EVAL_FLAGS` sets the option. Absent, it is off: the harness default
  for flags stays off, and 9a-3's settings (`rw`, `rwnt`, `rules9a`) pin it off explicitly. The new setting `rwtrim`
  is 9a-3's with trimming. A run with trimming records `rules_made_total`, `rules_removed_total`, `rules_removed`
  (by reason, kind and row), `rules_removed_list` ([name, reason, coverer]) and `trim_skipped`. New subcommand:
  `eval_run dimacs9a SPECS OUTDIR N SETTING`.
- **On by default** since the end of 9a-4: `CompileOptions.rewriteTrim := true`, so `solve_by_sat.rewriteTrim`
  defaults to true. It changes nothing without `rewrite`, which stays off by default. `rewrite`, `iffEq`, the
  selection and every other default are unchanged.

#### Tests

- **Off-switch.** With trimming off and `rewrite` on: `Test/m9a4_offswitch.sh` writes 20 DIMACS files (the 20
  specs of `eval/m9a4/specs_offswitch.jsonl`, setting `rw`, N = 3). They are byte-identical to
  `eval/m9a4/offswitch_md5.txt`, which was recorded with 9a-3's code (`719a9eb`) before building. With `rewrite` off:
  the 54 encodings of `Test/m8c1_offswitch.sh` are unchanged. Both are in `run_all.sh`. With trimming off, all 400
  `sizes_N5` records equal 9a-3's in every field but times and memory (`Test/m9a4_run.py check`).
- **Differentials** (`test_m9diff`, in `run_all.sh`). On each random forest with rules where trimming removes some,
  the reference prover runs on the untrimmed forest and the encoder on the trimmed one, for N = 1 to 5. The test
  needs at least 500 comparisons, at least 50 where the untrimmed proof uses a removed rule, and 0 mismatches.
- **Mutation check** (in `test_m9diff`). Leaving out one more rule, one that no clause covers at all
  (`coveredAtAll` false), must give at least one mismatch.
- **Lean suite** (`Test/m9a4_lean.sh`, in `run_all.sh`). The eight Lean test files run with `rewrite` and `iffEq` on,
  trimming off and on, with the model check (`checkBounds`). Every call has the same outcome both ways. A proved
  call has the same least proof size, found by searching downward from the proof. No decoder, internal or model-check
  error appears outside the mutation tests.
- **Stop rule** (`Test/m9a4_stopcheck.sh`, in `run_all.sh`). `eval_driver.py m9a4-selftest` checks 14 hand-made
  cases. End to end, a real run exits 0 with its true expectation and 11 with a hand-made wrong N.
- **`Test/M9Lean.lean`**:
  - a duplicate removed, shown in `verbose`;
  - a rule covered by `Eq.trans`;
  - the rule list with trimming off;
  - the `rewriteLiberal` guards and a proof that only liberal rules give;
  - the default guards (`rewriteTrim` on, `rewriteLiberal` off);
  - twins, with trimming on, of the four exact `verbose` rule lists of 9a-2, which are now pinned off.

#### Deviations and decisions

- **A testing-only tactic option, `solve_by_sat.outcomeLog`** (a file path). Each call appends a line
  "file:line:col [mutant ]outcome", where the outcome is "proof least k", "noproof N" or "error …". A line
  "# rules n left out m" counts the rules. `Test/m9a4_lean.sh` compares these lines with trimming off and on. The
  least proof size is found by searching downward from the proof (as for `checkBounds`), because `(nodes := N)` alone
  does not say which N a proof needs. The option changes nothing else.
- **The `mutant` marker.** M9Lean's mutation tests (`iffEqMutant`, `rewriteContextMutant`, `rewriteIneligibleMutant`)
  expect decoder errors, so the suite's check for a decoder error leaves out calls marked `mutant`. Their outcomes are
  still compared off against on.
- **Sorted logs.** Lean 4.36 elaborates theorem bodies in parallel, so the order of log lines is not fixed. The
  comparison sorts the lines.
- **9a-2's suite check pins trimming off** (`Test/m9a2_lean.sh`, settings `on` and `liberal`), so that it stays 9a-2's
  check. Likewise, the four exact `verbose` guards of 9a-2 in `Test/M9Lean.lean` pin it off, each with a twin with it
  on (as milestone 8 did for R1).
- **The stop rule (6.3), as built** (`m9a4_stop` in `Test/eval_driver.py`, exit 11). It stops on a decoder failure.
  It also stops when a goal that 9a-3 proved at N3 is proved at another N, or is not proved although the run gave an
  answer at N3: some N ≥ N3 was UNSAT or exited early, the N loop ended with no proof up to Nmax, or a crash record
  passed N3 (`last_N` > N3). A timeout, memout or crash at an N ≤ N3 with no such answer is a limit, not a stop, as
  in 9a-3's lost-proof rule (a run that ends within every limit). A goal that 9a-3 did not prove never stops the
  run; a proof found for one is reported.
- **The pilot projection overestimated the run.** It projected 7.5 h, against 2.57 h measured. It counted each pilot
  crash at the 300 s watchdog, but every crash was the memory cap, at 23 to 86 s. The projection was under the 24 h
  bound either way, so the full run started at once.
- **The first end record failed, and was rerun.** In `eval/m9a4/run_all_first.log` (285.6 min), the three-settings
  Lean suite (`Test/m8c1_lean.sh`) failed on two of the new 9a-4 guards in `Test/M9Lean.lean`. They are the
  duplicate example of 6.3 and the example covered by `Eq.trans`. Their exact `verbose` output includes the CNF size,
  which depends on R1 and R2: with both off, 13,005 and 23,994 clauses, where the guards expect 6,682 and 11,927.
  The proof and the rules left out are the same in all three settings. Both guards are now pinned to
  `nodeBounds` and `exclusivePairs` on, the defaults they were written under, as milestone 8 pinned its exact
  guards. `M9Lean.lean` then passes in all three settings, and the end record was run again. Every other section of
  the first log passed.

#### Results

- **Tests.** All pass (`eval/m9a4/tests/`, cut from the end record by `Test/m9a4_tests.py`). Test output:
  - Off-switches: 54 of 54 and 20 of 20 DIMACS files byte-identical.
  - Differential with trimming: 286 forests with 719 rules removed, 1,430 comparisons, 88 where the untrimmed proof
    uses a removed rule, 0 mismatches.
  - Mutation: 605 comparisons, 236 mismatches.
  - Lean suite with trimming off and on: 191 calls, all equal (77 proved with the same least size, 102 no proof,
    12 other errors); 73 calls with rules removed.
  - Stop rule: 14 of 14 hand-made cases, plus exit 0 and exit 11 end to end.
- **Measurement** (countOnly, N = 5, 400 specs):
  - Rules: 4,589 made; 228 removed as duplicates, 1,160 as covered; 3,201 kept.
  - The largest groups are `refl` and `symm` at a type, covered by the same rule made for H's polymorphic `Eq` atoms
    (`H` row): 340 and 312.
  - Next comes `Eq.subst.1`, a duplicate of `Eq.trans` (166) or covered by H's `Eq.trans` (110).
  - Shape matches kept by the conditions: 256 for a non-ground compound value, 35 for a ground value only in rules,
    27 for data positions, 3 for types.
  - Clauses over the 300 rewriting specs: 1,737,612,591 → 1,496,009,084, ratio 0.8610. Matching shrinks most
    (0.598), decomposition 0.878, groundness 0.834. Per spec: median 0.890, from 0.567 to 1.000.
- **Decision rule.** 0.8610 ≤ 0.9, so the rerun was made.
- **Rerun** (400 runs, 2.57 h of driver time, against 9a-3's 2.53 h; the stop rule did not fire):
  - **194 proved against 9a-3's 193.** No proof lost, every one at 9a-3's N (171 with the same skeleton). One gained:
    `main:A/Nat.add_right_comm` (rewrite_A), a timeout at N = 5 in 9a-3, proved at N = 6 in 21.1 s.
  - On the 193 goals proved in both: clauses at the proof's N pooled 0.851, total time pooled 0.790.
  - **89 runs end at a higher N or with another outcome.**
    - 54 timeouts and 16 crashes reached a higher N.
    - 12 timeouts at N became crashes at a higher N: trimming finished N within the time, and the next N's CNF passed
      the 2.5 GB cap.
    - 3 timeouts and 1 crash became "no proof up to Nmax"; 2 crashes became timeouts at the same N.
    - No run ended at a lower N.
  - All 79 crashes are the memory cap in the SAT phase.

Regression: `Test/run_all.sh` exit 0 on the tree of this commit (milestones 0 to 9a-4, with the 9a-4 off-switch, Lean
suite and stop rule; 0 FAIL lines), 286 min (17:17 to 22:03), `eval/m9a4/run_all_end.log`. The first end record
(`eval/m9a4/run_all_first.log`) failed only on the two guards described above.

### 9b: family 1, the motive is the current goal (M9_PLAN 5, amendment 6.4; 30 November 2026)

**Start.** `git pull` on `m9`: already up to date at `5489611`. `lake build`: no work. Machine checks of CLAUDE.md:
cgroup v2 with `memory` delegated to the user service, `vm.overcommit_memory = 1`, `systemd-run --user`, python3,
elan, toolchain 4.36.0 with its CaDiCaL 2.1.2; Intel i7-10510U, 8 threads, 7.6 GB. Nothing has changed since 9a-4's
end record, so `eval/m9a4/run_all_end.log` (exit 0) is the start record. M9_PLAN.md with the three edits of the
9b prompt has md5 `66674d240c3bd7d41202e800edc78b91`, as required (commit `9a8d414`).

**The benchmark (5.3), committed before any 9b code.** `Test/MathBench.lean`, 40 theorems in namespace
`MathBench`, 8 per area (logic, orders, divisibility and parity, sets as predicates, lists). Each statement is the
goal; the harness reads it as a Tier A goal (the theorem's type). Each proof uses only `intro`, `rcases`/`obtain`,
`exact`, `apply`, `constructor`, `rw` and term-mode projections and constructors (`absurd` for ex falso); none uses
`decide`, `simp` or `omega`. It compiles on 4.36.0, and every lemma name was checked there (`Int.lt_or_ge` does
not exist; `Int.lt_or_le` does). H lists the lemmas the proof names, checked against the source mechanically.
Labels: `cases` when the proof eliminates an `∨`, an `∃` or `False` (`rcases`/`obtain` on `∨` or `∃`, `absurd`),
`rewrite` when it rewrites with an equation, `both`, `neither`; `∧`/`↔` projections count for neither. Counts:
cases 20, both 10, neither 7, rewrite 3. The manifest `eval/m9b/bench.jsonl` (key `bench:<name>`, `thm`, area,
statement as written, H, label) is written by `Test/m9b_bench_manifest.py`. `Test.MathBench` is added to the
`EvalLib` roots of `lakefile.toml` so that the harness can import it. md5:
- `Test/MathBench.lean` `209df0ca7a391b8000ea05617f764b15`
- `eval/m9b/bench.jsonl` `e81d31ba67737403108d7bf02f5bdae4`

`solve_by_sat` has not been run on them.

#### The argument (5.1), written before any 9b code

**Notation.** An *elimination clause* e has no head. Its child indices are, in order, its premises, its data
positions (both those of the clause c it is made from, on fresh variables), then its cases. Each case i of e
is a *case position* j = (e, i): a pseudo position that no node solves. It has a frame (see 2 below), an
eigenvariable x for `Exists.elim`, and the case hypotheses, which are clauses local to j (`caseOf j`). New
literals, allocated only when the forest has cases:
- zc(β, j): β is case child i of a node applying e;
- r(α, β): β is a case child of α (any elimination clause, any case);
- rs(β): β resumes.

`False.elim` has one ordinary premise, the position `False`, and no cases.

**Two parts of 5.1 do not hold as written.** Claude Code stopped here (step 4). The owner approved both fixes and the three deviations below (M9_PLAN amendment 6.5, 30 November 2026).

1. *"The parent link copies the elimination clause's frame into β's goal slots. Those static variables are
   distinct from g's, so the two do not clash."* This holds for vars(e), the fresh copies of c's variables, when
   g does not lie below e in the forest. It fails in two cases:
   - when c is a local hypothesis or a split path of one: then Env(e) is the goal frame of the position g₀ that
     c is local to, and the resumed g can be any position below g₀, whose frame contains g₀'s;
   - when g lies below e (e applied inside the proof of one of its own premises): then g's frame contains vars(e).

   In both cases slot (β, goal, v) gets two links. The resume link sets it to α's goal slot, the value in the
   instance of g that α solves. The case link sets it to α's clause slot, the value in e's instance, which comes
   through the introducer link of e (from the node that entered g₀) or from e's own variables. Those are
   different instances when g₀ (or e) is entered twice on the path, so the two values can differ. Both are
   equalities, so the clash only over-constrains: it is a lost proof, never a false one.

   **Fix:** the case position's frame is a fresh copy v′ of every variable v of e's frame, recorded as a pair
   (v′, v). The exception is a root eigenvariable, which keeps its name: the root is entered only at node 0, and
   every copy of a root eigenvariable is linked, through parent, introducer and resume links, to node 0's code.
   So its two links always agree. Keeping root eigenvariables unrenamed matters for `rewrite`. A case
   hypothesis such as `x = a` with `x` a root eigenvariable keeps the source symbol `eig:x`, and its contexts
   keep the row `root` (M9_PLAN 3.1). The case link is then cl(α, e) ∧ y(α, β, kᵢ) ⇒ L(β, goal, v′) =
   L(α, clause, v). The case hypotheses are compiled with v′ for v; their Lean free variables are e's, so
   their proofs are unchanged.
2. *"A node's `u` names a node that entered its goal position"* together with *"built-in rules of g stay
   usable at a resuming node"*. A built-in rule needs `cl(β, c) ⇒ u(β, β)` (SPEC 6.3), so at a resuming β
   it names β itself. **Fix:** the entering restriction applies to the local clauses that are not built in. A
   built-in rule at a resuming β reads β's own goal slots, which the resume links make α's. Its proof term
   reads only the target.

Everything below assumes these two fixes.

**The proof class (SPEC 2.2, extended).** A node solves an *instance* of a proposition position g: the target
under the values of g's frame, together with a context of hypotheses and eigenvariables. Besides SPEC 2.2's
step, a node may apply an elimination clause e, at any proposition position and with no head to match:
- c's clause variables get values (determined arguments and typing as for any clause), and its premises and
  data positions are proved by children that enter their positions;
- for each case i, there is a *case child* that solves the **same instance**. It introduces no binders of g.
  Its context is the parent's plus the case hypotheses of i, instantiated by e's values, and plus the fresh
  eigenvariable x for `Exists.elim`.

`False.elim`'s premise is an ordinary child at the position `False`. Scope is extended: x may occur only in
values of clause variables of nodes in the case child's subtree, the case child included. A case hypothesis
that does not compile as a clause is absent. The size is still the number of nodes. In Lean such a tree is
`Or.elim h (fun a => p₁) (fun b => p₂)`, `Exists.elim h (fun x a => p)` or `False.elim p`, with motive the
target.

**The encoding.** Each family of SPEC 6, then the refinements. *Completeness* means a proof of the class gives a model; *soundness* means a model gives a proof.

The model from a proof is built as follows:
- number the nodes breadth first, and give each node its cl and gp, with gp = g for a case child;
- set the y of every child edge, case edges at their case index;
- set zc, r and rs to their meanings;
- for u: a local clause of g₀ names the node that **entered** g₀ and introduced it; a case hypothesis names its
  case child; a built-in rule names its own node;
- label every object and slot by its value. At a case child, a slot of g's frame holds the value in the resumed
  instance, a copy v′ holds v's value in e's instance, and x holds its eigenvariable code.

- **6.1 node assignment.** Unchanged: a case child solves exactly one position. zc, r and rs are in no
  at-most-one group.
- **6.2 tree shape, with case children.**
  - A case index k of e is required like a premise: cl(α, e) ⇒ some y(α, β, k). No `gp` clause names its
    position. Instead the resume clause r(α, β) ∧ gp(α, g) ⇒ gp(β, g) applies for each proposition position g.
  - Definitions, both directions:
    - cl(α, e) ∧ y(α, β, k) ⇒ r(α, β) and zc(β, j) for each case index k of e;
    - r(α, β) ⇒ ∨ y(α, β, k) over all case indices k;
    - r(α, β) ∧ y(α, β, k) ⇒ ∨ cl(α, e) over the e that have k as a case index;
    - zc(β, j) ⇒ ∨_α y(α, β, kⱼ), and zc(β, j) ∧ y(α, β, kⱼ) ⇒ cl(α, eⱼ);
    - r(α, β) ⇒ rs(β), and rs(β) ⇒ ∨_α r(α, β).
  - Completeness: these hold of the real tree. Soundness: an active β ≠ 0 has exactly one parent edge, so in
    every model rs(β), r(α, β) and zc(β, j) are true exactly when β is a case child (of α, of case j), and a
    case child's position is its parent's, by the resume clause and the at-most-one.
  - A model of the plan's per-clause form (`cl ∧ y ∧ gp ⇒ gp`) is a model of this one and conversely, so r
    only shares the condition among elimination clauses (it is what makes the resume links per node pair rather
    than per elimination clause).
- **6.3 context.**
  - Global clauses: unchanged.
  - A local clause of g₀ that is not built in: also u(δ, γ) ∧ cl(δ, c) ⇒ ¬rs(γ). Its introducer is a node that
    entered g₀. In the proof one exists among δ's ancestors (or δ itself), since only entering nodes introduce
    binders. In a model it is the node whose free variables the decoder uses.
  - A case hypothesis h of j: cl(δ, h) ⇒ some u(δ, γ), and u(δ, γ) ∧ cl(δ, h) ⇒ zc(γ, j); with u ⇒ anc, γ is a
    case child of j that is δ or an ancestor of δ. This is the locality of 5.1.
  - Built-in rules: unchanged (fix 2). An elimination clause made from a local hypothesis is local like it. One
    made from a case hypothesis is local to j like it.
- **Matching (6.4), now absent for elimination clauses.**
  - Only the kind filter remains: ¬gp(α, g) ∨ ¬cl(α, e) for a data position g.
  - Elimination clauses have no head objects, so they add nothing to decomposition (6.5) or to the candidates
    of 6.8.
- **Links (6.6), with resume links and the elimination frame in the case child's goal slots.**
  - Parent links for e's premises and data positions are as for any clause.
  - The case link is that of fix 1, for the pairs (v′, v) with v′ below j.
  - Resume links: r(α, β) ∧ gp(α, g) ⇒ L(β, goal, v) = L(α, goal, v), for v in g's goal frame that occurs
    below g. **eig(g) is always linked**, whatever frame pruning says: an eigenvariable goal slot is a grounding
    candidate (6.8), so a resuming node's copy must never be free.
  - Introducer links are unchanged. For a case hypothesis they read the case child's copies.
  - Completeness: every link equates two copies of one value. Soundness: a case child's target, and the targets
    of the built-in rules it may apply, are α's instance; a case hypothesis at δ is Aᵢ under α's values of e.
- **Eigenvariables, scope and escape (6.7), with x's code at β and the conditional eigenvariable constraint.**
  - For b in eig(g): gp(β, g) ∧ ¬rs(β) ⇒ L(β, goal, b) = code(β, b). Entering nodes get fresh codes; a case
    child keeps α's values through the resume link.
  - For x of j: zc(β, j) ⇒ L(β, goal, x) = code(β, x). Codes are 1 + β·|E| + i over all eigenvariables, case
    eigenvariables last, so they are distinct.
  - The occurs check, escape propagation and scope (`cl(α, c) ⇒ ¬esc(s, γ)` for γ > α, and `⇒ anc(γ, α)` for
    γ < α) are unchanged. A clause variable at a node outside β's subtree has no esc bit β, and x's code has
    esc {β}, so x occurs only in β's subtree.
  - x cannot reach the resumed target either. The goal slots at α used below it have esc ⊆ α's ancestors and α
    itself. This is shown by induction on node order:
    - an entering node's slots are its own codes or its parent's clause slots, which have esc ⊆ the parent's
      ancestors and itself by scope or by induction through the introducer link;
    - a case child's slots are its parent's;
    - every slot that is read is linked, by frame pruning's argument.
  - Completeness: in the proof, a clause variable mentions only eigenvariables in scope, which belong to entering
    ancestors or to case children on its path.
- **Groundness and typing (6.8).**
  - The candidates are unchanged, plus x's slot at β (activation zc(β, j)).
  - A resuming node's eigenvariable slots stay candidates. Their labels equal the entering node's, so the
    decoder reads the entering node's free variables for them.
  - e's variables have no head to fix them, so groundness alone determines them (SPEC 2.2, "Determined
    arguments").
  - The copies v′ and x get type templates, compiled under the renaming.
- **Refinements of SPEC 6.10.**
  - Symmetry breaking: a breadth-first renumbering keeps every case edge and resume.
  - Pair pruning, candidate pruning and the ladder: unchanged.
  - Frame pruning: below(j) is the variables below j's clauses and x's type, and below(e) also contains v for
    every (v′, v) with v′ in below(j).
  - Exclusive pairs: no new objects; the groups are those of 6.1.

**Node bounds (6.10.1), with weak bounds for elimination clauses.**

Definitions:
- c ▷ g holds for an elimination clause and every proposition position g.
- A premise or data position p of e gets d(p) = 1 + b(e), where b(e) = min over g of max(d(g), e(e)), as for
  any clause.
- A case position j of e gets d(j) = b(e) + 1.
- The scope term of a case hypothesis, and of an elimination clause local to j, is e(h) = d(j).
- cs(e) = 1 + Σ s(p) over e's premises + the number of cases: each case child counts 1.
- zc(β, j) is live only if d(j) ≤ β.

Why they hold in every model:
- A node solving g is at depth ≥ d(g). For entering nodes this is as before. A case child is deeper than its
  parent, which solves the same g.
- An introducer that is a case child of j has depth ≥ d(j): its parent applies e at depth ≥ b(e).
- The subtree of a node solving g, entering or resuming, has at least s(g) nodes. It applies some c′ with
  c′ ▷ g, and an elimination node has at least 1 + Σ s(p) nodes in its premise subtrees plus at least 1 node
  per case child.
- Indices in a subtree are distinct and in [α, N), so α + s ≤ N.
- The early exit is unchanged.

The bounds are weak. Every proposition position g has s(g) ≤ cs(e) for each live e. With `False.elim`,
s(g) ≤ 1 + s(False). The plan accepts this. The check on models is that every node of every decoded proof
(`checkBounds`), and every case edge's zc, are live in the tests and the differentials.

**Size: the estimate of 5.1.**
- New variables: N²/2 for r, N for rs and N·J for zc (J case positions).
- Definitions: O(N²·(K + Σ cases)) small clauses, with K the number of distinct case indices.
- Resume gp clauses: N²·G/2.
- Resume links: about N²·G·F·W in all. Because r is shared, this does not depend on the number of elimination
  clauses, which is less than the plan's estimate of once per case.
- Case links: N²·Σⱼ |frame(j)|·W/2, like the premise links of 6.6.
- Elimination clauses add no matching beyond the kind filter, and no decomposition.

The alternatives:
- **Copies** would add one goal position per (elimination clause, case, goal position), each with copies of
  g's local and built-in clauses, and nest when case splits nest. That multiplies G, and with it node
  assignment, matching (N·G·C·a·W) and links, by up to (1 + cases) per level.
- **Per-goal elimination clauses** would multiply the elimination clauses by G. With them grow their clause
  variables (groundness N²·M·(T + E)·W) and links (N²·A·F·W each).

5.4 measures the clauses added per family.

**Accepted deviations (amendment 6.5)**: the shared resume literal r (6.2 above), eigenvariable slots always
resume-linked (6.6 above), and no elimination clause for `∃` over a proposition. Further details, which are not
changes to the plan:
- A head `∃ x : P, A` over a proposition gives no elimination clause (its eigenvariable would be a proof; SPEC 2.1),
  and a note says so.
- The four mutation checks are:
  - the resume clauses and links dropped;
  - the eigenvariable constraint without ¬rs;
  - x's code dropped;
  - the ¬rs clause of 6.3 dropped. Since the decoder takes a goal-local clause's proof from its introducer's
    free variables, naming a resuming node is then a decoder rejection.

#### The build (5.1, with amendment 6.5)

**Options.** `CompileOptions.cases` (default false), the option `solve_by_sat.cases`, and `(cases := b)`, last in the
tactic call. With `cases` off no elimination clause, case position or `False.elim` is made, J = 0, and none of the new
variables or clauses is allocated. The off-switches show it (below).

**Forest** (`SolveBySat/Forest.lean`):
- `ElimKind` (`or`, `ex`, `falso`) and `CasePos` (elimination clause, case index, `frame` of (copy, original)
  pairs, `eig`, `hyps`), with `Forest.cases`.
- Clause fields `elim`, `cases` and `caseOf`, and `Clause.isGlobal`, which is false for goal-local and case-local
  clauses alike.
- Every use of `localOf` that means "global" was checked: the reference prover, the context family, introducer links,
  R1's scope term, `Rules.rowOf`, and trimming. A clause local to a case position is never treated as global.
  - `Rules.rowOf` requires `isGlobal` for the `hvars` row.
  - `Rules.atomLocs` skips elimination clauses, which have no head atom.
  - `trimCheck`'s condition 7 refuses a case-local or elimination clause as a cover: a rule must stay available
    where the case hypothesis is not.
- `varsBelowAll` adds the case positions, and `dropClauses` renumbers their clause ids.
- `Forest.addCases` (pure) builds the same structure on test forests from a splitting oracle, with `copies := false`
  as the mutation of fix 1.

**Compiler.** `compileClauseAlong` takes `caseOf` and an `elim` flag. After a clause whose head on its split path is
`A ∨ B` or `∃ x, A` (an H constant, a local hypothesis or a case hypothesis; not built-in, data or rule clauses), the
same statement is compiled again with `elim := true`. That gives fresh variables and fresh copies of its premise
positions, no head, and the case positions (`compileCases`).
- For each case, every frame variable except a root eigenvariable gets a fresh static name (fix 1). Its free
  variable's kind and its level parameter map are switched to the copy while the case hypothesis is compiled, and
  its type template is the variable's under the copies.
- For `∃`, x is a fresh eigenvariable of the case position. `∃` over a proposition gives no elimination clause, with
  a note (amendment 6.5).
- Each split path of a case hypothesis that does not compile is left out, with a note and a record in
  `Compiled.casesLeftOut`.
- `False.elim` is one global clause, origin `.falseElim`, with the premise position `False`.
- New origin `.caseHyp j idx`.

**Encoder:**
- Variables zc, r and rs, after u.
- Tree shape: case indices are required, with cl ∧ y ⇒ r and zc.
- Family "12 cases (case children, resume)": the definitions of r, rs and zc, and the resume clauses.
- Context: case-local clauses name a zc node, and other goal-local clauses that are not built in name a node with ¬rs.
- Matching: elimination clauses have none.
- Family "13 cases (case and resume links)": the case links over the copies, and the resume links over g's frame
  below g plus eig(g).
- Eigenvariables: the constraint is conditioned on ¬rs, and x gets its code at zc.
- x's slot is a grounding candidate, and its type template is built at zc.
- The rank width counts the case eigenvariables' type templates, and `idx` counts their codes.
- R1: d(j), e(h) = d(j), cs(e) with one node per case, and dead zc literals.
- Testing-only mutations `resumeMutant`, `eigUncondMutant`, `caseEigMutant`, `resumeIntroMutant`, also through the
  tactic option `solve_by_sat.casesMutant`.
- `readSkeleton` reads the case children; `renderSkeleton` shows a case child's binders.

**Decoder:**
- `Or.elim A B tgt h m₁ m₂`, `Exists.elim.{u} α p tgt h m` (m : ∀ x : α, p x → tgt), and `False.elim.{0} tgt p`, all
  checked against Lean 4.36 (`Or.elim : a ∨ b → (a → c) → (b → c) → c`, `Exists.elim.{u}`, `False.elim.{u} {C : Sort u}`).
- The premises are replayed first, then each case child on its body: it introduces the case binders, not g's.
- A goal-local clause whose introducer resumes is rejected. That is the decoder rejection of the `resumeIntro`
  mutation.
- An eigenvariable candidate at a case child is read at the node that entered the goal, or as the case child's own
  x.

**Reference prover.** `prove` enters a position and calls `attempt`, which applies one clause to an instance. An
elimination clause matches no head, proves its premises and data positions, then runs `attempt` on the **same
instance** for each case, with the case hypotheses (envs through the copies) and, for `∃`, a fresh eigenvariable in
scope there only. One node is reserved per remaining case.

**Tactic and harness:**
- `verbose` reports `cases: elimination clauses Or.elim n, …; k case positions; left out: …`, plus a note per path
  left out. `checkBounds` also checks every case edge's zc.
- The harness: `cases` in `SOLVE_BY_SAT_EVAL_FLAGS` sets `CompileOptions.cases`.
  - Each run with cases records `elims` (made, by kind), `case_positions` and `cases_left_out`; a proof also records
    `elims_used` (by kind) and `elim_nesting`.
  - `run == "bench"` imports `Test.MathBench`.
  - Setting `rwtrimcases` (9a-4's `rwtrim` with cases) for `sizes9a`.

**Deviations (recorded):**
- **Where the tests live.** The Lean tests of 5.2 are in `Test/M9Lean.lean`, as 5.2 says. The nested split's least N
  is 9: `Or.inr` first, then the inner split, rather than 10.
- **The proof of `m9b_rewrite` (4 nodes) uses** `Exists.elim`, the substitution rule made from the case hypothesis
  `a = f k`, and `∀ k, P (f k)`.
- **Testing only: `outcomeLog` and heartbeats.** The 9a-4 option `outcomeLog` re-solves every smaller N inside one
  tactic call. On `(∃ x, P x ∧ Q x) → ∃ x, P x` at N = 10 with `cases`, that exceeded the default heartbeats in a
  scratch run. The same call without `outcomeLog` succeeds at N = 10 (a 10-node proof that repeats `Exists.elim`) and at its least
  N, 3.

#### Tests (5.2)

- **Off-switches.** `Test/m8c1_offswitch.sh`: 54 of 54 DIMACS byte-identical, with `cases` off and every other option
  at its default. `Test/m9b_offswitch.sh`: 20 of 20 DIMACS of 9a-4's off-switch specs at N = 3 byte-identical to
  9a-4's code, in its run setting `rwtrim` (iffEq, rewrite, rewriteTrim on) with `cases` off. The md5 sums
  (`eval/m9b/offswitch_md5.txt`) were recorded with `eval_run` built at `006e8bc`, before any 9b code, in a worktree.
- **Lean tests** (`Test/M9Lean.lean`, section 9b), each at its least N with the model check, each failing with the
  no-proof message at N − 1 and with `(cases := false)` at N:
  - `A ∨ B → B ∨ A` (5);
  - `(∃ x, P x ∧ Q x) → ∃ x, P x` (3);
  - `A → ¬A → B` (3);
  - the nested split (9);
  - `Nat.le_total` with a goal that needs both cases (5);
  - the split path `D ∧ (A ∨ B)` (5);
  - `rewrite` with an `∃` hypothesis whose case hypothesis is `a = f k` (4).

  Also:
  - `#print` guards of the three terms;
  - the escape test `∀ y, (∃ x, P x) → P y`, no proof at N = 6;
  - the `verbose` report of the case hypotheses of `Classical.em` left out (its disjuncts are clause variables).
- **Fix 2** is `m9b_or_comm`: the only nodes that solve the root are node 0 and the two case children, so every 5-node
  proof applies `Or.inr`/`Or.inl` at a resuming node.
- **Differentials** (`Test/M9bDiff.lean`, `test_m9bdiff 600 4`): 600 random forests, 550 with case positions. Heads
  include `Or(A, B)`, `Ex(A[ξ])` and `False`, global and local, plus `False.elim`.
  - Every N from 1 to 5: 3,000 comparisons, 588 provable, **0 mismatches**.
  - 251 proofs use an elimination clause (Or.elim 21, Exists.elim 90, False.elim 283 nodes), and 73 nest two.
  - Node bounds on every decoded model: 0 violations.
- **Fix 1** (in `test_m9bdiff`): a hand-made forest. `L : ∀ n, ((A n ∨ B n) → T n) → S n` enters its premise position
  twice on one branch, at `n := k1` and `n := f k1`, and the outer hypothesis must be split inside the inner instance.
  The reference and the encoder both find the least N = 8. With `copies := false` the encoder loses the proof at N = 8,
  while the reference still proves it.
- **Mutation checks** (in `test_m9bdiff`):
  - resume links dropped: 549 mismatches;
  - the eigenvariable constraint unconditional: 71;
  - x's code dropped: 45;
  - `u` may name a resuming node: 197 instances where the CNF, plus "some goal-local clause names a resuming
    introducer", is satisfiable with the mutation, and 0 without it. The decoder rejects such a model: a goal-local
    proof is its introducer's free variable.
- **The Lean suite with `cases` on** (`Test/m9b_lean.sh`), with the model check and `cases` off and on: 212 calls, 80
  proved at the same least size, none lower, no expected failure became a proof, 120 no proof in both, 12 other errors
  in both (the mutation checks' expected decoder errors). No proof lost.
- **Stop rules** (`Test/m9b_stopcheck.sh`): the driver's self-test passes, 20 of 20 hand-made cases. End to end, group
  R's control `main:B/UInt16.toFin_ofNatTruncate_of_le/0` with its true expectation gives exit 0, proved at N = 2.
  With a hand-made expectation of N = 1 it gives exit 12.
- Under the 9a-2 and 9a-4 suite settings (rewrite on, liberal), the 9b section changes only the `verbose` guard's
  listed rules (liberal), which `m9a2_classify.py` counts as a message difference.

#### Evaluation (5.4; `eval/m9b/EVAL9B.md`)

- **The run.** The pilot's projection was 16.0 h, under the bound of 24 h, so the full run was made as planned, detached
  (`Test/m9b_full.sh`). It took about 2 h 40 min (08:19 to 10:59). The projection counted each pilot crash as the
  300 s watchdog, but the crashes came much sooner. **No stop rule fired** (exit 12, or 3 for a decoder failure) in
  any run. All 117 crashes are the 2.5 GB memory cap in the SAT phase.
- **Group B, the benchmark** (40 goals; proved per setting):
  - every milestone 9 option off: 7;
  - `cases`: 24;
  - `iffEq` and `rewrite`: 9;
  - all three: 30.
  - By label, with `cases` and with all three:
    - neither: 7 of 7 in every setting, each at the same N;
    - cases: 17 of 20 with `cases`, 16 of 20 with all three;
    - rewrite: 2 of 3 with `rewrite` (none without it);
    - both: 5 of 10, with all three only.
  - Not proved in any setting:
    - labelled cases: `set_union_inter_distrib` and `list_mem_map_of_forall` (no proof up to 10), and
      `list_mem_append_comm` (out of memory at N = 6 or 7);
    - labelled rewrite: `list_mem_singleton`;
    - labelled both: `order_ge_or_lt_of_le`, `div_add`, `div_mul_of_or`, `parity_even_add`, `list_forall_mem_cons`.
  - `list_cons_subset_cons` is proved at N = 8 with `cases`, but runs out of memory at N = 7 with all three.
  - Every goal proved in two settings is proved at the same N in both.
  - 17 of the 24 proofs with `cases` use an elimination node (Or.elim 13, Exists.elim 4, False.elim 7 nodes), and 4
    nest two or more. The other 7 are the neither goals.
- **Group F** (49 goals, all of E5's population, Tier A 43 and Tier B 6): 2 proved, neither of them proved in
  milestone 7. Both are family 1 alone:
  - `A/Or.elim`, at N = 5;
  - `A/Or.resolve_left`, at N = 5.
  - The other two goals of family 1 alone, `A/exists_prop'` and `A/Int.coe_lcm_dvd_iff`, have no proof up to 10.
  - None of the 45 goals that also need family 3A is proved: 19 have no proof up to 10, 10 time out and 16 crash.
    Several end at a lower N than in milestone 7, whose setting had no node bounds, `iffEq`, `rewrite` or `cases`.
- **Group R** (9a-4's 400 specs with `cases`): 198 proved against 9a-4's 194.
  - **No proof lost**; all 194 are at 9a-4's N.
  - 4 gained. 3 timeouts in 9a-4 are proved at the same N. `…utf8DecodeChar?.isUTF8ContinuationByte_of_assemble₃_eq_some_right/22`,
    a timeout at N = 9 in 9a-4, is proved at N = 2 by `False.elim` of a local hypothesis.
  - Of the 202 runs proved in neither:
    - 149 end with the same outcome at the same N;
    - 43 end at a higher N (33 with the same outcome);
    - 4 end at a lower N;
    - 6 change outcome at the same N.
- **Sizes** (countOnly, N = 5, every spec of F and R measured in both settings):
  - Pooled clause ratio, with cases over without: F 1.598, R 1.070. Decomposition grows most (F 1.850, R 1.084).
  - Per spec: median F 1.074, R 1.000. Families 12 and 13 together are under 0.3% of the clauses with cases.
  - The largest per-spec ratios (up to 431,005, `main:A/String.Pos.prev_le`) are 5 specs whose encoding without cases
    stops at the early exit (s(root) > 5) and with cases does not, since an elimination clause can solve the root.

#### Deviations and decisions (9b)

- The nested split's least N is 9, not the 10 first written (see Tests).
- `outcomeLog` (testing only) can hit the heartbeat limit with `cases` on at large N, because it re-solves every
  smaller N in one call. The same call without it succeeds.
- `eval/m9b/report.py` was changed once after the data was in, and only in what it prints. Its comparison of group R
  with 9a-4 counted only changes of outcome kind; it now also splits the unproved runs by the N at which they ended,
  as 9a-4's notes did. No input, setting, limit or stop rule changed.

#### Surprising (9b)

- **Times are not comparable with 9a-4's.** On the N where both runs report unsat, the median ratio to 9a-4 is 0.571
  for solve time (250 pairs over 1 s) and 0.459 for encode time (157 pairs over 1 s). This is although the CNFs with
  cases are larger, so it points to the machine's state during 9a-4's run, not to the encoding.
  - So group R's 43 unproved runs that end at a higher N, and the 3 timeouts proved at the same N, are not evidence
    for `cases`. Only the proof at N = 2, impossible without `False.elim`, is.
  - The 4 that end lower are the larger CNFs passing the memory cap sooner.
- The projection was six times the actual time, because crashes are fast here.

Regression: `Test/run_all.sh` on the tree of this commit (milestones 0 to 9b, with the 9b off-switch, differentials,
Lean suite and stop rules), 166 min (11:00 to 13:46), `eval/m9b/run_all_end.log`: 0 FAIL lines, every section's
verdict PASS, and no error in the Lean files. Its only error messages are the expected ones, which 9a-4's end record
also has: the mutation checks, and the 9a-2 classifier's listed differences (87 against 9a-4's 86; the extra is the
9b `verbose` guard under the liberal setting, noted under Tests). The detached launch did not record the exit
status itself.

### 9b-m: the new machine, memory reruns and the liberal variant (M9_PLAN 6.6; 30 November 2026)

Measurement only: nothing in `SolveBySat/` changed, nor the selection or any default.

#### The new test machine (recorded 30 November 2026)

- CPU: Intel Core i7-3930K @ 3.20 GHz (3.8 GHz max, 1.2 GHz min), 6 physical cores (12 threads), 1 socket, 12 MiB L3.
- RAM: 16,313,516 kB (15.6 GiB; `free -h` 15Gi), about 2 GiB in use before any run. Swap: 2 GiB partition
  (`/dev/sda2`), unused by the runs (below).
- Disk: the working tree is on `/dev/sda3`, a rotating disk (Seagate ST2000DM001, 2 TB), so the solver inputs
  (`OUTDIR/tmp`) are written to it. The old machine had an NVMe disk.
- OS: Arch Linux, kernel 7.3.6-arch1-1; systemd 262 (262.2-1-arch); Python 3.14.10.
- Lean 4.36.0 (commit 611c117bfaf7), installed with elan 4.4.0 from `lean-toolchain`; its bundled CaDiCaL 2.1.2.
- cgroup v2; the user manager delegates `cpu memory pids`.
- `vm.overcommit_memory = 1`, set at run time and in `/etc/sysctl.d/99-overcommit.conf` (it was 0).
- The driver gives both the run slice and each shard's scope `MemoryMax=<cap>M` and `MemorySwapMax=0`. Checked on
  this machine: a scope and a slice made that way have `memory.swap.max` 0, so no run swaps.
- While runs go, only Firefox, htop and Claude Code run beside them (owner's rule).
- Set-up: the repository was already cloned here (on `main`); `m9` was checked out at `f663244`; git's identity on this machine is set in the repository only, to the one on
  the earlier commits. The first `lake build` of every target failed once with no error message beyond the failed
  modules' names, and passed when run again with nothing changed. There was no OOM kill in the kernel log.

#### Harness additions (before any 9b-m run)

None of them changes what the encoder or decoder accept; with none of the new flags set, every earlier run is
unchanged.

- `eval_run run|sizes`: `rewriteLiberal` in `SOLVE_BY_SAT_EVAL_FLAGS` sets `CompileOptions.rewriteLiberal` (it was
  pinned off). `sizes9a` settings `rwtrimlib` and `rwtrimcaseslib`: 9b's `rwtrim` and `rwtrimcases` with the liberal
  variant.
- `Test/eval_driver.py`:
  - the 9b-m stop rules, `SOLVE_BY_SAT_EVAL_M9BM=<expect.jsonl>`, exit 13 (`m9bm_stop`; hand-made cases in
    `m9bm-selftest`, which is in `run_all.sh`);
  - `OUTDIR/peaks.jsonl`: the slice's `memory.peak` for each shard attempt, reset through the driver's descriptor
    before it, with the keys started. With one run per shard it is the run's peak.
- `Test/m9bm_run.py` (the stage's steps), `Test/m9bm_start.sh` (suite, calibration, pilot) and `Test/m9bm_full.sh`.

#### What was run

- `Test/m9bm_start.sh` (30 November 19:48 to 1 December 01:31): the full suite, the calibration at 2.5 GB, the sizes
  consistency check, the pilot (5 memory reruns, 5 + 5 liberal runs and the 2 named goals, 10 liberal sizes specs) and
  the projection: **12.9 h** (memory reruns 3.4, liberal group R 6.0, liberal sizes 3.4).
- `Test/m9bm_full.sh` (01:31 to 12:50, with the stop below in between): every run, then the liberal sizes, then
  `m9bm_run.py check`, all stop rules again against the final references: **649 results, 0 stops**. No stop rule
  fired during the runs either (no exit 12 or 13, no decoder failure).
- The report, `eval/m9bm/MEASURE.md` from `eval/m9bm/report.py`, regenerates byte-identically (three runs, hash
  seeds 1, 999 and 12345).

#### Results (MEASURE.md has the tables)

- **The suite at the start:** exit status 0, 292 min (`eval/m9bm/run_all_start.log`). It took 166 min on the old
  machine.
- **Calibration** (2.5 GB): the stop rule holds. Answers agree on all 415 N that both machines answered; the 46 goals
  proved on both are proved at the same N. **This machine is slower:** median ratio to 9b's times 1.545 for solving
  (49 N over 1 s; quartiles 1.440 and 1.684) and 1.562 for encoding (10 N). Nine outcomes differ, all at a limit:
  two proofs of 9b become timeouts (`bench:div_trans` N = 9, `main:B/UInt32.toUInt16_sub/0` N = 9), six timeouts
  end one N lower, and one 2.5 GB crash is a timeout at the same N.
- **The memory reruns** (117 at 10 GB, one per shard): 3 proved, 6 no proof ≤ 10, 102 solver timeouts, 6 still at the
  10 GB cap, no watchdog. Peaks: median 5,745 MB; 10 under 2.5 GB, 45 from 2.5 to 5 GB, 40 from 5 to 7.5 GB, 22 over.
  76 ended at a higher N than 9b's crash, 30 at the same N, 11 lower. The proofs: `bench:list_cons_subset_cons`
  (B_all, N = 8), `main:A/Std.DTreeMap.Internal.Impl.balanced_balanceL!` (R, N = 10),
  `main:B/Std.ExtDTreeMap.Const.size_insertMany_list_le/5` (R, N = 3). Proved per setting with the reruns in place of
  9b's crashes: B_all 31 (9b 30), R 200 (198); the other settings unchanged.
- **The liberal variant** (10 GB), against strict (9b's, or its rerun's): group B 30 against 31, group R 188 against
  200. **5 goals are proved only with `rewriteLiberal`:** `bench:list_mem_singleton` (N = 4), `bench:order_ge_or_lt_of_le`
  (N = 8), `main:A/Int.le_of_add_le_add_left` (N = 8), `main:A/Int.lt_add_of_sub_left_lt` (N = 7),
  `main:B/Option.choice_eq_some/9` (N = 3). **18 goals proved strictly are not proved liberally**, each at a limit
  before strict's N (17 timeouts, 1 crash at 10 GB); no proof is found at a higher N. Timeouts rise from 162 to 178 in
  group R, crashes at 10 GB from 5 to 23. Strict's results of the runs 9b finished come from the faster machine: of
  the 18, 4 are in the calibration, and strict selection proved only one of them on this machine
  (`bench:list_mem_of_mem_cons_of_ne`, N = 6).
- **The five named goals:** proved with `rewriteLiberal`: `B/Option.choice_eq_some/9`, `A/Int.le_of_add_le_add_left`
  (both in `lib_named`, 9a-3's setting with cases, and in `lib_R`), `list_mem_singleton`, `order_ge_or_lt_of_le`. Not
  proved: `list_forall_mem_cons` (timeout at N = 7; strictly a timeout at N = 10).
- **Sizes at N = 5:** the consistency check gave 40 of 40 records equal to 9b's. Liberal over strict, pooled clauses:
  F 1.805 (48 pairs), R 6.622 (400 pairs); median per spec F 1.787, R 3.472; most of the growth is in decomposition
  (R 7.350) and groundness (R 4.547). Rules made before trimming: F 507 → 1,255, R 4,610 → 12,697; kept: F 373 → 829,
  R 3,220 → 8,548. One spec raised an internal error (below).

#### Owner decisions during the run (1 December 2026)

- Before the pilot: go on to the full run whatever the projection, without waiting for approval (6.6 said to
  propose a reduction and wait above about 24 h). The projection was 12.9 h, so the decision was not needed.
  `Test/m9bm_chain.sh` started the full run when the start script ended with "done".
- After the internal error below: record it and go on (`PROMPT_m9bm_fix.md`). Every internal error is recorded
  with its point, setting, rule name and message, and none is skipped or retried with other settings. It is not a
  stop rule, but more than 10% of the liberal sizes specs with one stops the sizes (`Test/m9bm_run.py`, `IE_LIMIT`).
  Liberal and strict sizes are compared only on the specs that compiled in both. The fix is the first item of the
  selection-breadth stage, with a regression test on this spec, a mutation check, a sweep showing that strict
  selection's rule sets are unchanged, and a rerun of every liberal result the error affected.

### 9b-m: a loose bound variable in the liberal selection (1 December 2026)

- **The record.** The liberal sizes (`eval_run sizes9a … rwtrimcaseslib`, N = 5) stopped at 09:27 with exit 3 on the
  group F spec `main:A/List.getElem?_of_mem` (`eval/m9bm/sizes_N5/results.jsonl`, key
  `main:A/List.getElem?_of_mem|rwtrimcaseslib`, status `internal_error`), after 44 specs had been measured. The message:
  the compiled rule `rw.Exists.congr.1@H#23` (local to none) is
  `[Eq (∃ (_ : LT.lt ?i#102 (List.length ?u_1#99 ?α#100 ?l#101)), ?a#103) (∃ (_ : …), ?b#104), Eq ?a#103 ?b#104]`,
  not the selection's clause, which has `bvar:0` where the compiled one has `?i#102` (and `κ0, κ1, κ2` for `u_1, α, l`).
  The full message is in MEASURE.md, section 5.
- **Diagnosis.** `Rules.select` (`SolveBySat/Forest.lean`) makes the liberal variant by visiting every node of every
  atom (`nodePaths atom #[]`) and making a rule at each term position, with no check on the path from the atom to the
  node. It therefore reaches nodes under a binder (a `lam` body) of an H statement: here the inner `∃ (h : i <
  l.length), …` under the H lemma's outer `∃ i`. The node's context (`blank`) keeps the node's non-term arguments as
  they are, so the outer binder's variable stays loose in it (`bvar:0`). The compiler builds the rule's statement
  from the term and abstracts that variable as a clause variable (`?i`), so the compiled clause is not the
  selection's, and the shape check (`installRule`, `Compile.lean`) raises the internal error. The rule is global, not
  local to a case (the owner's first guess, a case eigenvariable, was wrong, as they noted).
- **Why strict selection never makes such a rule** (from the code): a strict spine runs from an atom's root down to
  an occurrence of a source symbol, and each step must be a term position of the node it leaves (`isTerm`, from the
  node's signature, `sigKey`). A binder node (`lam`, `pi`) has no signature, so a spine that passes one is counted in
  `broken` and gives no rule. So no strict rule is made below a binder, and no strict rule can have a loose bound
  variable in its context.
- **No finished run is affected.** The shape check runs on every rule the compiler installs, so every rule of a
  finished run matched its selection. Of the 649 results of the runs (calibration, memory reruns, liberal), none has
  an outcome other than proved, no proof ≤ 10, timeout or crash, and none is an internal error. 9b's strict sizes
  (898 records) and the sizes check (40) are all `ok`. The liberal runs covered groups B and R only; group F is in the
  liberal sizes alone.
- Nothing in `SolveBySat/` changed.

Regression: `Test/run_all.sh` exit 0 at `29a1c1b` (milestones 0 to 9b-m, with the 9b-m stop rules: 25 passed, 0
failed), started 1 December 2026 12:52:47, ended 18:31:56, 339 min, on the new machine (`eval/m9bm/run_all_end.log`;
166 PASS lines, as in the start record `eval/m9bm/run_all_start.log`, exit 0 in 292 min). `SolveBySat/` is unchanged.

### 9a-5: selection breadth (M9_PLAN 6.7; 2 December 2026)

M9_PLAN amendment 6.7 and M9_DESIGN 6.5 (revised 2 December 2026) are the specification; both were edited as the owner
wrote them (md5 `f3e33687c9ea…` and `6c59a2447dc8…`) and committed first. CLAUDE.md records the 10 GB cap for every
evaluation on the new machine (decision 2) and that results are compared only within one machine (decision 3).

#### Step 1: the fix to the liberal variant

- **The fix** (`Rules.select`, `SolveBySat/Forest.lean`): in the liberal loop, a node whose context (`blank node sig`)
  is open (`Term.isOpen`: a `bvar:i` whose binder is outside it) gives no rule at any of its positions. Nothing else in
  the selection changed: strict selection, the spines and the keys are as before. `liberalExtra` (a count recorded by
  strict runs) is derived from the liberal candidates, so it falls where such a candidate existed (2 specs, below).
- **Testing-only option** `solve_by_sat.rewriteLiberalFixMutant` (`CompileOptions.rewriteLiberalFixMutant`, passed to
  `Rules.select` as `fixMutant`): the fix reverted. A call under it is marked `mutant` in the outcome log.
- **Tests** (`Test/M9Lean.lean`, section `liberalFix9a5`, in `run_all.sh` with the file): the goal
  `List.getElem?_of_mem` with H = `List.getElem?_eq_getElem, List.getElem_of_mem` (whose statement is
  `∃ i, ∃ h : i < l.length, l[i] = a`), `iffEq`, `rewrite`, `rewriteLiberal` and `cases`: the tactic call compiles and
  reports no proof at N = 1 (the search's message), and a `MetaM` check compiles it (28 rules) and, with
  `rewriteLiberalFixMutant`, gets the internal error `the compiled rule rw.Exists.congr.1@H#23 …` (the mutation
  check). The same internal error is what the code before the fix gives (the sweep's "before", below).
- **The sweep** (`Test/m9a5_sweep.py`, `eval_run rules9a5 SPECS RESULTS FLAGS`, a harness command that compiles without
  encoding and records each rule's name, kind, row, position, context, compiled clause (head, premises, variables,
  locality), and the rules dropped and trimmed). The (spec file, flags) pairs are those of the runs and sizes:
  9a-3's 400 specs with `iffEq,rewrite`; 9b's group B in its four settings, F and R with `rewriteTrim,iffEq,rewrite`
  (9b's `rwtrim` sizes) and with `cases` (runs and `rwtrimcases`); 9b-m's `lib_B`, `lib_R` and the liberal sizes of R
  and F (`…,cases,rewriteLiberal`), and `lib_named` (9a-3's flags with `cases,rewriteLiberal`, no trimming). 1949
  compilations, run with the binary before the fix (`.lake/build/bin/eval_run_9a5_before`, not committed) and after.
  - 1948 compiled before; their rule sets after the fix are identical (names, keys, contexts, rows, compiled clauses,
    and the dropped and trimmed lists): **0 differences**.
  - One failed before, the one 9b-m found: `main:A/List.getElem?_of_mem` with `…,cases,rewriteLiberal`, internal
    error. After the fix it compiles, with 28 rules.
  - `liberal_extra_total` fell from 24 to 23 for that spec in the two strict settings (`rwtrim`, `rwtrimcases`).
  - The comparison is `eval/m9a5/sweep/SWEEP.md`; the records are in `eval/m9a5/sweep/{before,after}/results.jsonl`.
- **The liberal sizes of that spec again** (`eval_run sizes9a … 5 rwtrimcaseslib` at 10 GB, `eval/m9a5/sizes_fix/`):
  status ok, 3,236,376 variables, 19,753,693 clauses, 28 rules (subst 5, congr 10, core 13), encoding 10.8 s, peak
  740 MB. Strict (9b's `rwtrimcases`): 775,567 variables, 3,973,862 clauses, 5 rules; ratio 4.97 in clauses.

#### Step 2: the middle variant, the argument (written before the code)

**Definitions as built** (`Rules.select`, `SolveBySat/Forest.lean`). Sources, source symbols (or `rewriteSymbols`),
terms of interest and the predicate `isTerm node k` are strict selection's: the terms of interest are the target of
every goal position that is not a data position (root path `[]`) and both sides of every source (paths `[2]`, `[3]`
of its `Eq` head).

- A node at path `q` of a term of interest with root `r` (`q` extends `r`, `q ≠ r`) is **reachable** if every step
  from `r` down to `q` is a term position: `isTerm (node at q[0:d]) q[d]` for every `d` from `|r|` to `|q| - 1`. This
  is the test a strict spine makes. A binder (`lam`, `pi`) has no signature, so `isTerm` is false there, and nothing
  under a binder is reachable; nor is anything inside a type, an instance or a level argument.
- An **open side** is a source side that is a variable owned by the source's own clause (`owners`).
- A reachable node `t` at `q` is an **endpoint** if it is
  - *strict*: `sym? t` is a source symbol (strict selection's condition, eigenvariables as `eig:v`);
  - *leaf*: a variable owned by a clause;
  - *open*: any node, when some source has an open side.
- **Types** (`typed` only): the type of a source side is its source's `Eq` type argument (`as[1]` of the head). The
  type of a node is given by the map `nodeTypes : (Loc × path) → Term` that the compiler passes in; a node not in
  the map has an unknown type. Two types *unify* if `Term.unifiableApart` succeeds after every eigenvariable is
  replaced by a constant `eig:v` on both sides: clause variables (term and level) are renamed apart and unify,
  eigenvariables are rigid, levels are terms. An unknown type unifies with everything.
- **`typed`**: the endpoints are the strict ones, the leaves whose type unifies with the type of some source (either
  side; both sides have the source's type), and, for each open side, the reachable nodes whose type unifies with
  that side's type.
- **`untyped`**: strict endpoints, every leaf, and every reachable node when some source has an open side.
- **`reach`**: every reachable node.
- **The rules** of a version: for each endpoint `q` (terms of interest in strict selection's order, nodes in
  pre-order), the occurrences of its spine, `(loc, q[0:d], q[d])` for `d` from `|r|` to `|q| - 1`, of kind `subst` at
  the atom's root (`d = 0`) and `congr` below, each keyed by `occKey?` (a context that fits no row gives none),
  deduplicated by key in order of first occurrence. Strict selection's loop and its records (`broken`, `noRow`,
  `liberalExtra`) are left as they are; the middle variant is a separate loop.
- **Options.** `CompileOptions.rewriteMiddle` (user option `solve_by_sat.rewriteMiddle`, `(rewriteMiddle := b)` in the
  call), off by default, uses `rewriteMiddleVersion` if set (testing option `solve_by_sat.rewriteMiddleVersion`,
  `typed`, `untyped` or `reach`), else the version chosen in step 3. With `rewriteLiberal` also on, the liberal
  variant is used.

**Containments, by key (before trimming).**

- *strict ⊆ `typed`*: strict selection's rules are exactly the spines to strict endpoints. Its loop takes the same
  terms of interest, the same nodes `q ≠ r` with `sym? t` a source symbol, and keeps a spine only when every step is a
  term position, which is reachability; the occurrences and `occKey?` are the same functions, so the keys are the
  same. Every strict endpoint is an endpoint of `typed`, whatever the types.
- *`typed` ⊆ `untyped`*: the endpoints of `typed` are those of `untyped` with a condition added, and the rules are a
  function of the endpoint set (a union of spines), so fewer endpoints give a subset of keys.
- *`untyped` ⊆ `reach`*: every endpoint is a reachable node.
- *`reach` ⊆ liberal (fixed)*: a rule of `reach` is an occurrence `(loc, p, k)` with `p` a node of an atom at `loc` and
  `k` a term position of it. Every `loc` is in `atomLocs`: a target of a goal position that is not a data position,
  or the head of a source, which is neither built in nor a data clause and, having an `Eq` head, is not an
  elimination clause. The liberal loop visits every node `p` of such an atom and every `k` with `isTerm`, with the
  same kind (`subst` iff `p = []`) and the same `occKey?`, so the key is in the liberal set unless the fix removes
  `p`. It does not: the path from the atom's root to `p` passes no binder (a binder has no signature, so `isTerm`
  fails at it; the step from an `Eq` head to its side is at the `Eq` node, which is not a binder), and an atom has no
  loose bound variable, so every `bvar:i` in `blank p` is bound inside `p`: the context is closed.
- These are containments of the selected keys. The rules built are the selected ones that pass the static motive
  check and compile; a key is built from its first occurrence, and occurrences with the same key have the same
  context, so whether it is built does not depend on the version. Step 3 checks the invariant on both the selected
  and the built keys.
- So each version can only add proofs at a given N (adding clauses removes no model of a smaller clause set's proof),
  and can lose them only to the limits.

**Node types for `typed`.** For a candidate endpoint at `q` (a reachable leaf, or any reachable node when some source
has an open side), its parent `p = q.pop` is a rigid node with a signature (the step from `p` passed `isTerm`), so the
compiler recorded it (`recordOcc`: expression, local context, instances). The node's expression is the parent's
argument `getAppArgs[q.back - sig.offset]`; its type is `inferType` in that context, instantiated and preprocessed,
compiled with `compileTerm` under the atom's level variables (`atomLevels`), with the compiler state saved and
restored, as `RuleTypes` are. This is computed only with `typed`, in `addRules`, and passed to the pure selection as the
map. A node whose parent was not recorded, or whose type fails to infer or to compile, is absent from the map.

**Why an unknown type counts as unifying.** The type condition removes an endpoint only when it is certain that no
instance of the node can be an instance of the side: equal terms have equal types, and two compiled type templates
that do not unify (clause variables renamed apart, since each use takes fresh copies; eigenvariables fixed) have no
common instance. Without a type there is no such certainty, so the endpoint is kept, as `untyped` keeps it. This
keeps `typed` ⊆ `untyped` without assuming anything about the missing type, and keeps strict ⊆ `typed`, since strict
endpoints never depend on types.

#### Step 2: the middle variant, built and tested

- **Code.** `Rules.Middle` (`typed`, `untyped`, `reach`), `Rules.Middle.chosen` (the version `rewriteMiddle` uses;
  `typed`, chosen in step 3), `isTermPos`, `termRoots`, `spineTo`, `openSources`, `middleCandidates`,
  `typesUnify` and the middle loop in `Rules.select` (parameters `middle`, `nodeTypes`, `middleMutant`), all in
  `SolveBySat/Forest.lean`. Strict selection's loop, the liberal loop and the records are unchanged. In the compiler:
  `CompileOptions.rewriteMiddle`, `rewriteMiddleVersion` (testing), `rewriteMiddleMutant` (testing),
  `middleNodeTypes` (the node types for `typed`, computed only then), and `RuleStats.selected` / `middle` (the keys
  selected before building and trimming, for the invariant of step 3). The tactic: `solve_by_sat.rewriteMiddle`,
  `(rewriteMiddle := b)` after `(rewriteLiberal := b)` and before `(cases := b)`, and the testing options
  `solve_by_sat.rewriteMiddleVersion` and `solve_by_sat.rewriteMiddleMutant` (a call under the latter is marked
  `mutant` in the outcome log). The shape check, the static motive check and trimming are unchanged.
- **Hand-made forests** (`test_m9a5diff`, `Test/M9a5Diff.lean`, in `run_all.sh`): 24 assertions over 7 forests —
  `nonterm` (a leaf at `Q`'s context position gives no rule), `binder` (a source symbol under `lam` gives no rule, in
  strict selection either), `openTyped` (an open side of type `T`: a node of type `T` gets its rule in `typed`, one of
  type `U` only in `untyped`), `openPoly` (a polymorphic open side keeps it), `openEig` (an eigenvariable type is
  rigid), `leaf` (a clause-variable leaf of type `T` is an endpoint in `typed`, not in strict selection; of type `U`
  only in `untyped`), `strict` (strict selection is exactly the two expected rules, and `typed` contains them), and the
  chain strict ⊆ `typed` ⊆ `untyped` ⊆ `reach` ⊆ liberal on each. All pass. **Mutation checks**, each caught:
  `noReach` by 8 assertions, `noStrict` 2, `noLeaf` 2, `noOpen` 4, `typeOff` 3, `typeInvert` 6.
- **Differentials** (same executable, 600 random forests of `Test/M9Diff.lean`'s generator, N = 1 to 5, node types
  from its typing oracle): `typed` 6076 rules, 3000 comparisons, 795 provable, 453 proofs using a generated rule;
  `untyped` 6796 rules, 453; `reach` 7003 rules, 455; **0 mismatches** in each. The chain holds on all 600 forests.
- **Reported, not a test**: the reference with the liberal rules has a proof at a lower N (≤ 5) than with strict
  selection's on 12 of the 600 forests, and than with `typed`'s, `untyped`'s or `reach`'s on **0**; each version is
  lower than strict selection on the same 12.
- **Off-switch** (`Test/m9a5_offswitch.sh`, in `run_all.sh`): with `rewriteMiddle` off, the 20 off-switch specs in
  `rwtrimcases` give DIMACS byte-identical to the code before 9a-5 (`eval/m9a5/offswitch_md5.txt`, written with the
  binary built before the fix); `Test/m9b_offswitch.sh` (the 20 in `rwtrim`) and `Test/m8c1_offswitch.sh` (the 54,
  every option off) pass too: 20/20, 20/20, 54/54.
- **Lean tests** (`Test/M9a5Lean.lean`, in `run_all.sh` on its own: about 3.5 min): `MathBench`'s
  `list_mem_singleton` (N = 4) and `order_ge_or_lt_of_le` (N = 8), with 9b-m's H and `iffEq`, `rewrite`, `cases`, are
  proved as theorems (kernel-checked) with `rewriteMiddle` in `typed`, and `#print` shows the proofs; with
  `rewriteMiddle` off, no proof at the same N. `Test/M9Lean.lean` passes with the new code.

#### Step 3: selection, before any run

- **The invariant** (`python3 Test/m9a5_run.py keys`, then `invariant`; `eval_run keys9a5`, every version with
  trimming off; `eval/m9a5/selection/keys.jsonl`, `INVARIANT.md`): strict ⊆ `typed` ⊆ `untyped` ⊆ `reach` ⊆ liberal
  (fixed), by key, before trimming, on the keys selected and on the keys of the rules built (the equality core
  included). It was checked for every spec of groups B (40), F (49) and R (400), in both of 9b's settings with rewrite,
  and for `lib_named`'s two specs: 980 records, **0 violations, 0 internal errors**.
- **Qualification** (`qualify`; `eval/m9a5/selection/qualify.json`): all 7 recorded liberal proofs (`lib_B` 2,
  `lib_R` 3, `lib_named` 2) use only rules that are in `typed`'s, `untyped`'s and `reach`'s rules for their spec and
  setting. Strict selection misses 1 or 2 keys of each. **All 5 goals qualify for every version by the check**, so the
  qualification runs of 6.7 were not needed (`qualify-runs` ran none).
- **The choice: `typed`** (`eval/m9a5/selection/CHOICE.md`), the first rule of 6.7: all 5 goals qualify for it.
  `Rules.Middle.chosen` is `typed`, the version `rewriteMiddle` uses (`rewriteMiddleVersion` stays testing-only).
- **Sizes at N = 5** (`countOnly`; `Test/m9a5_sizes.sh` → `eval/m9a5/sizes_N5/`; settings
  `rwtrimcasesmid{typed,untyped,reach}`, which are 9b's `rwtrimcases` with `rewriteMiddle` and the version; 10 GB):
  all 1347 records were ok, with no internal error. Strict is 9b's `rwtrimcases` (`eval/m9b/sizes_N5`; clause counts
  do not depend on the machine). Liberal is 9b-m's `rwtrimcaseslib`, with step 1's record for
  `main:A/List.getElem?_of_mem`, so F's liberal ratio is now 1.853 (9b-m: 1.81, without that spec). Clauses pooled,
  with the median per spec in brackets; rules are those kept after trimming:

  | group | version | / strict | / liberal | specs over 10× strict | rules kept (strict, liberal) |
  | --- | --- | ---: | ---: | ---: | ---: |
  | F | `typed` | 1.582 (1.555) | 0.854 (0.944) | 1 | 679 (378, 857) |
  | F | `untyped` | 1.663 (1.688) | 0.897 (0.944) | 1 | 708 |
  | F | `reach` | 1.667 (1.694) | 0.900 (0.947) | 1 | 731 |
  | R | `typed` | 3.893 (1.844) | 0.588 (0.789) | 18 | 5788 (3220, 8548) |
  | R | `untyped` | 4.539 (2.639) | 0.685 (0.883) | 37 | 6549 |
  | R | `reach` | 5.053 (3.083) | 0.763 (0.930) | 67 | 7428 |

  No spec of any version is smaller than strict selection's or larger than liberal's (in clauses). The peak resident
  memory of a sizes process was at most 809 MB. SELECT.md has the counts by family and the rules by kind and row.

#### Step 4: the runs (10 GB, milestone 7's limits)

- **Pilot** (`python3 Test/m9a5_run.py runs pilot --publish`, then `project`): 5 runs per part, 0 stops; the projection
  for the rest was 7.3 h (`eval/m9a5/pilot/PROJECTION.md`), under 6.7's bound of 48 h, so the full runs went ahead.
- **Full runs** (`setsid nohup Test/m9a5_full.sh > eval/m9a5/full_driver.log 2>&1 &`; `eval/m9a5/runs/`): strict_B and
  strict_R (9b's B_all and R settings, `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases`), then mid_B and
  mid_R (the same with `rewriteMiddle`, `typed`). 880 results, **0 stops** in the driver and in `check` afterwards (each
  mid result against the same spec's strict result), no decoder failure, no internal error. About 7 h.

  | part | results | proved | no proof ≤ 10 | solver timeout | crash (oom) |
  | --- | ---: | ---: | ---: | ---: | ---: |
  | strict_B | 40 | 29 | 4 | 7 | 0 |
  | mid_B | 40 | 30 | 2 | 8 | 0 |
  | strict_R | 400 | 196 | 27 | 176 | 1 |
  | mid_R | 400 | 194 | 15 | 185 | 6 |

- **The 5 goals** that 9b-m proved only with the liberal variant are all proved with `typed`, each at the liberal N
  (4, 8, 8, 7, 3). Strict selection on this machine proves none of them: 4 are "no proof ≤ 10", and
  `B/Option.choice_eq_some/9` is a timeout at N = 7.
- **Lost to `typed`:** proofs that strict selection finds and `typed` does not, each ending at the solver's limit at
  or before strict selection's N. B has 1 (`list_mem_of_mem_cons_of_ne`, N = 6). R has 5
  (`Std.DTreeMap.Internal.Impl.Const.get!_erase!_self/10` N = 3, `Std.HashMap.Raw.getElem!_eq_getD_default/0` 5,
  `Std.Internal.List.getValue?_eq_some_getValueD` 6, `String.Pos.prevn_zero` 6, `Nat.add_right_comm` 6). No stop
  rule fires: the middle runs did not answer at those N. Every goal proved by both variants is proved at the same N
  (28 in B, 191 in R). On those goals, the time of a `typed` run over strict's is median 0.96 and pooled 1.16 in B,
  and median 1.13 and pooled 1.96 in R.
- **Elsewhere in R:**
  - 10 goals certified "no proof ≤ 10" with strict selection become timeouts with `typed`;
  - 5 timeouts become oom crashes at 10 GB;
  - of the 127 goals whose outcome class is the same at a different last N, 123 stop at a lower N with `typed`.
- These are the 9a-5 results on the new machine. strict_B and strict_R are the same-machine baseline for 9b-2 and 9c
  (decision 3).

#### Step 5: the report

`python3 eval/m9a5/report.py` writes `eval/m9a5/SELECT.md` from the data files alone. It covers the fix and the
sweep, the invariant, qualification, the sizes per version, the runs, and the random forests. It regenerates
byte-identically, twice under `PYTHONHASHSEED=1` and once under 777. The data guard was checked by removing
mid_R's results and one result of strict_B: each time it exits 1 and writes nothing. `--draft` prints a partial
report to stdout without the runs' guard and never writes SELECT.md.

#### Deviations

- The sizes' strict and liberal columns are not remeasured: clause counts do not depend on the machine. Strict is
  9b's `rwtrimcases`; liberal is 9b-m's `rwtrimcaseslib`, with step 1's record for the one spec it lacked. Only the
  three versions were measured here.
- `Test/M9a5Lean.lean` pins `rewriteMiddleVersion := typed`, which is also `rewriteMiddle`'s version (`Middle.chosen`).
- `Test/m9a5_full.sh` and `Test/m9a5_end.sh` are the detached wrappers, as in 9b-m.
- **The first end record failed** (`eval/m9a5/run_all_end_fail1.log`: exit 1, 410 min, tree `ca7370c`). One test
  failed: step 1's regression test in `Test/M9Lean.lean` (`liberalFix9a5`), in `Test/m8c1_lean.sh`'s `off`
  setting (`nodeBounds` and `exclusivePairs` off). It hit the default heartbeat limit (200000) instead of giving its
  expected message. It passed in the plain run and in the r1 and r1r2 settings; it had not been run in `off` before.
  - The cause: without R1 there is no early exit at N = 1. The liberal compilation of `List.getElem?_of_mem` is
    large (section "Step 1"), and the same answer, "no proof with at most 1 nodes", with no internal error, takes about
    2 min 13 s (1.5 s with R1).
  - The fix is `set_option maxHeartbeats 0 in` for that call only, so it asserts the same message in all three
    settings. It is not pinned to R1, because `off` would then go unchecked. With it, `Test/M9Lean.lean` passes
    with the flags off (6 min 52 s) and with R1 (1 min 37 s).
  - `SolveBySat/` is unchanged. The end record was then taken again.
- Nothing else deviates: no default changed except adding `rewriteMiddle` (off), and no pre-registered spec, setting
  or limit changed.

Regression: `Test/run_all.sh` exit 0 at `c392413` (milestones 0 to 9a-5: test_m9a5diff, the 9a-5 off-switch,
`Test/M9a5Lean.lean` and the 9a-5 stop rules, 20 passed, 0 failed), started 3 December 2026 07:13:33, ended 14:39:55,
446 min, on the new machine (`eval/m9a5/run_all_end.log`, 201 PASS lines; the first record,
`eval/m9a5/run_all_end_fail1.log`, exit 1, is explained under "Deviations"). In `SolveBySat/`: the fix to the liberal
variant, and the middle variant behind `rewriteMiddle`, off by default (version `typed`). No other default changed.

### 9c: family 2, case analysis and structural induction on data (M9_PLAN 6.8; 3 December 2026)

**Start.** On `m9` at `9ab44ea` (9a-5's end record, `run_all` exit 0 at `c392413`), on the new machine. M9_PLAN.md with
amendment 6.8 has md5 `4fc222c768df3d8c384918c820158a1b`, as required (commit `526a5da`); M9_DESIGN.md is unchanged
(`6c59a2447dc8b4fe1ab45ef862dcec8d`).

#### Step 2: the benchmark, committed before any 9c code

`Test/MathBench2.lean`, 40 theorems in namespace `MathBench2`, 8 per area (case analysis; induction on `Nat`;
generalised hypothesis; lists; user-defined types). The user-defined types are in the file: `MyNat` (`z`, `s`) with
`MyNat.add` and its two equations as theorems (`MyNat.add_z`, `MyNat.add_s`, both `rfl`), `Tree` (`leaf`,
`node : Tree → Nat → Tree → Tree`) and the structure `Pt` (`x y : Nat`). Each proof uses only `intro`, `induction`,
`cases`, `rcases`/`obtain`, `exact`, `apply`, `constructor` and `rw`; none uses `simp`, `omega` or `decide`. Every
lemma name was checked on 4.36.0 (for example `Nat.add_one_pos : 0 < n + 1`; `Nat.succ_pos` and `Nat.le_succ` are
stated with `succ` and were avoided; `List.not_mem_nil {a} : ¬a ∈ []`). No lemma takes a function argument.

Above each theorem a comment gives H, the label and the hand count with its breakdown. The hand count counts the
induction or case node as 1, each case child as the node of the clause it applies, and each use of an induction
hypothesis as 1. Labels: `induction` 32, `induction+rewrite` 5, `induction+cases` 2, `induction+cases+rewrite` 1.
`Test/m9c_bench_manifest.py` writes `eval/m9c/bench2.jsonl` (key `bench2:<name>`, `thm`, area, statement as written, H,
label, count, breakdown) and checks H against each proof mechanically: H is exactly the qualified constants the proof
names, less `Or.inl`, `Or.inr`, `False.elim` and the user types' constructors. `Test.MathBench2` is added to the
`EvalLib` roots of `lakefile.toml` and to `run_all.sh`'s build line, so its proofs compile in `run_all`. md5 (commit
`8cab963`):
- `Test/MathBench2.lean` `aec817e2496fdac34ba19e47d50f6039`
- `eval/m9c/bench2.jsonl` `a391c2fafafddb750ad277d1a79db769`

`solve_by_sat` has not been run on them.

#### Step 3: the eliminators, checked against the toolchain

**How to find the registered eliminators.** The attributes `@[induction_eliminator]` and `@[cases_eliminator]`
(`Lean/Meta/Tactic/ElimInfo.lean`) fill the environment extension `Lean.Meta.customEliminatorExt`. Its state's `map`
is keyed by `(induction : Bool, #[type names])`. The query the tactics use is
`Lean.Meta.getCustomEliminator? (targets : Array Expr) (induction : Bool) : MetaM (Option Name)`; the targets are
expressions *of* the type (for example an fvar `n : Nat`), not the type: on `#[mkConst ``Nat]` it answers `none`.
`Lean.Meta.getElimInfo name` gives `motivePos`, `targetsPos` and `altsInfo` (name and number of fields per minor).
The registrations in core and Std on 4.36.0 are:
- `Nat` (`Nat.recAux`, `Nat.casesAuxOn`) and `Decidable` (`Decidable.falseTrueCases`, both);
- `BitVec` (`BitVec.cons_induction`) and `Std.ExtDHashMap` (`Std.ExtDHashMap.inductionOn`), induction only;
- `Std.ExtDTreeMap` (`Std.ExtDTreeMap.inductionOn`, both) and `Std.PlausibleIterStep` (`Std.PlausibleIterStep.casesOn`),
  cases only.

**The eliminators 6.8's default picks.** "Shape" is the shape the encoding assumes: a motive over the major premise
only (its type has exactly one binder), and one minor premise per case (`altsInfo` has one entry per constructor).
Every eliminator below has it. The motive's sort is `Sort u`, instantiated at `u := 0` for a proposition.

| type | induction (default) | cases (default) | cases: fields | induction: fields (IH) |
| --- | --- | --- | --- | --- |
| `Nat` | `Nat.recAux` (registered) | `Nat.casesAuxOn` (registered) | `0`: 0; `n + 1`: 1 | 0; 2 (`n`, IH on `n`) |
| `List α` | `List.rec` | `List.casesOn` | `[]`: 0; `head :: tail`: 2 | 0; 3 (IH on `tail`) |
| `Bool` | `Bool.rec` | `Bool.casesOn` | `false`, `true`: 0 | 0, 0 |
| `Option α` | `Option.rec` | `Option.casesOn` | `none`: 0; `some val`: 1 | 0; 1 |
| `Pt` (structure) | `MathBench2.Pt.rec` | `MathBench2.Pt.casesOn` | `{ x, y }`: 2 | 2 |
| `Tree` | `MathBench2.Tree.rec` | `MathBench2.Tree.casesOn` | `leaf`: 0; `node a a_1 a_2`: 3 | 0; 5 (IH on `a`, `a_2`) |
| `MyNat` | `MathBench2.MyNat.rec` | `MathBench2.MyNat.casesOn` | `z`: 0; `s a`: 1 | 0; 2 (IH on `a`) |

Their types, exactly as `ppExpr` prints them on 4.36.0:
- `Nat.recAux : {motive : Nat → Sort u} → motive 0 → ((n : Nat) → motive n → motive (n + 1)) → (t : Nat) → motive t`
  (motivePos 0, targetsPos #[3]). `0` is `OfNat.ofNat Nat 0 (instOfNatNat 0)` and `n + 1` is
  `HAdd.hAdd Nat Nat Nat (instHAdd Nat instAddNat) n (OfNat.ofNat Nat 1 (instOfNatNat 1))`, the same terms as in
  `Nat.add_one_ne_zero : n + 1 ≠ 0` and `Nat.zero_add : 0 + n = n`.
- `Nat.casesAuxOn : {motive : Nat → Sort u} → (t : Nat) → motive 0 → ((n : Nat) → motive (n + 1)) → motive t`
  (targetsPos #[1]).
- The raw ones (the testing option): `Nat.rec : {motive : Nat → Sort u} → motive Nat.zero → ((n : Nat) → motive n →
  motive n.succ) → (t : Nat) → motive t` and `Nat.casesOn : {motive : Nat → Sort u} → (t : Nat) → motive Nat.zero →
  ((n : Nat) → motive n.succ) → motive t`.
- `List.rec : {α : Type u} → {motive : List α → Sort u_1} → motive [] → ((head : α) → (tail : List α) → motive tail →
  motive (head :: tail)) → (t : List α) → motive t` (motivePos 1, targetsPos #[4]); `List.casesOn : {α : Type u} →
  {motive : List α → Sort u_1} → (t : List α) → motive [] → ((head : α) → (tail : List α) → motive (head :: tail)) →
  motive t`.
- `Bool.rec : {motive : Bool → Sort u} → motive false → motive true → (t : Bool) → motive t`; `Bool.casesOn :
  {motive : Bool → Sort u} → (t : Bool) → motive false → motive true → motive t`.
- `Option.rec : {α : Type u} → {motive : Option α → Sort u_1} → motive none → ((val : α) → motive (some val)) →
  (t : Option α) → motive t`; `Option.casesOn` the same with `t` before the minors.
- `MathBench2.Pt.rec : {motive : Pt → Sort u} → ((x y : Nat) → motive { x := x, y := y }) → (t : Pt) → motive t`;
  `Pt.casesOn` the same with `t` first.
- `MathBench2.Tree.rec : {motive : Tree → Sort u} → motive Tree.leaf → ((a : Tree) → (a_1 : Nat) → (a_2 : Tree) →
  motive a → motive a_2 → motive (a.node a_1 a_2)) → (t : Tree) → motive t`; `Tree.casesOn : {motive : Tree → Sort u}
  → (t : Tree) → motive Tree.leaf → ((a : Tree) → (a_1 : Nat) → (a_2 : Tree) → motive (a.node a_1 a_2)) → motive t`.
- `MathBench2.MyNat.rec : {motive : MyNat → Sort u} → motive MyNat.z → ((a : MyNat) → motive a → motive a.s) →
  (t : MyNat) → motive t`; `MyNat.casesOn : {motive : MyNat → Sort u} → (t : MyNat) → motive MyNat.z →
  ((a : MyNat) → motive a.s) → motive t`.
- `Prod.rec : {α : Type u} → {β : Type v} → {motive : α × β → Sort u_1} → ((fst : α) → (snd : β) → motive (fst, snd))
  → (t : α × β) → motive t` (motivePos 2).
- `Fin.rec : {n : Nat} → {motive : Fin n → Sort u} → ((val : Nat) → (isLt : val < n) → motive ⟨val, isLt⟩) →
  (t : Fin n) → motive t`.
- `Vector.rec : {α : Type u} → {n : Nat} → {motive : Vector α n → Sort u_1} → ((toArray : Array α) →
  (size_toArray : toArray.size = n) → motive (Vector.mk toArray size_toArray)) → (t : Vector α n) → motive t`.

In `T.rec` the induction hypotheses follow all the fields; in `Nat.recAux` the hypothesis follows its field. The
encoding reads each minor premise's telescope: a binder whose type is `motive x` is a hypothesis on x (x must be a
field: the structural test), every other binder is a field.

**6.8's candidate test on these types** (`getConstInfoInduct`: numParams, numIndices, `all`, `isNested`,
`isReflexive`; the sort after the parameters):

| type | params | indices | sort | test as written | note |
| --- | ---: | ---: | --- | --- | --- |
| `Nat`, `Bool`, `MyNat`, `Tree`, `Pt` | 0 | 0 | `Type` | accepts | |
| `List α`, `Option α` | 1 | 0 | `Type u` | accepts | |
| `Prod α β` | 2 | 0 | `Type (max u v)` | accepts | |
| `Fin n` | 1 | **0** | `Type` | **accepts** | a structure: `val : Nat`, `isLt : val < n` |
| `Vector α n` | 2 | **0** | `Type u` | **accepts** | a structure: `toArray : Array α`, `size_toArray : toArray.size = n` |

**`Fin n` and `Vector α n` are not indexed on 4.36.0** (numIndices 0 for both): `n` is a parameter and the constraint is
a Prop field. The prompt's "`Vector α n` (indexed)" does not hold on this toolchain, and 6.8's test, as written, accepts
both. (Also seen: `Subtype` has a Prop field too and is in `Sort (max 1 u)`; `PUnit` is in `Sort u`, so its sort can be
`Prop`; `Int` is accepted, two non-recursive cases.) Amendment 6.9 (fix 1) narrows the test; the table with the fix is
in the argument below.

#### The argument (6.8), written before any 9c code

**Notation.** A goal position g has its frame: env(g), the variables of the enclosing scope, then its own binders
x₁ … xₙ in order. Its own binders are data binders (eig(g)) or Prop binders (hyps(g)); the Prop binder xᵢ gives the
local clauses of g with origin `localHyp g i` (its split paths, its ↔ paths with `iffEq`, the elimination clauses made
from it with `cases`), and a data binder of function type with a data result gives the local data clause with origin
`localHyp g i` (milestone 5). Write pos(c) = i for such a clause. The other clauses local to g are the built-in rules
of its target and, at the root, the generated rules of 9a-2; they have no position.

A *candidate* is a pair (g, b) with b ∈ eig(g) whose type passes the candidate test (below, with 6.9's fix 1), g a
proposition position. For it the compiler makes one *induction clause* (6.9's fix 2, below; two only by its
exception), an elimination clause in 9b's sense with no head, no variables and no premises, which matches g only. Each has one case position j per minor premise
of its eliminator. A case position of an induction clause (a *re-entry position*) records:
- its candidate (g, b);
- its fields: fresh static names f₁ … f_m, j's case eigenvariables, with their types;
- its case term t_j: the argument of `motive` in the minor's conclusion, over the fields and the parameters, for
  example `f₁ + 1`, `f₁ :: f₂`, `Tree.node f₁ f₂ f₃`, `false`;
- its hypotheses: the induction hypotheses (for a structural induction only), clauses local to j (`caseOf j`).

**The candidate test (6.8 with 6.9's fix 1).** The type of b, after `whnfR` and `instantiateMVars`, is `T ps` with T
an inductive type (`getConstInfoInduct`) and ps exactly its parameters, and:
1. its sort after the parameters is never `Prop` (`Level.isNeverZero` on the result level, so `Type u`; `PUnit`,
   `Sort u`, is out);
2. `numIndices = 0`, `all.size = 1` (not mutual), `isNested = false`;
3. **every constructor field is data:** for each constructor, every binder after the parameters has a type that is not a
   proposition and not a `∀` (so `isReflexive` is false and there is no field of function type);
4. **every recursive field has exactly the type `T ps`** (the same parameters, syntactically after instantiation);
5. the eliminator of the rule (below) exists, has the shape (one target, a motive with one binder, one minor per
   constructor) and each minor's hypotheses are `motive f` with f one of its fields.

A binder that fails is reported in `verbose` with the failing condition, and gets no rule.

*Fields whose type depends on an earlier field* (as in `Sigma`, `snd : β fst`, or `S` with `n : Nat` and
`v : Fin n`): **accepted.** At β the fields are introduced in order, each with a fresh code (6.7); a field's type
template may name the slots of earlier fields, which are set at the same zc(β, j), exactly as g's own binders after b
may depend on earlier binders, whose types are per-node templates over β's slots (6.8 below). The decoder introduces
the fields in the minor's order, so each type is the Lean type of its fvar. A field whose type the compiler cannot
compile (for `Sigma`, `β fst` applies a variable, outside SPEC 2.4) makes the rule absent, with a note, as a failed
motive does.

With the fix, on 4.36.0:

| type | test | rule | why |
| --- | --- | --- | --- |
| `Nat` | accepts | induction (`Nat.recAux`) | recursive (`n`) |
| `List α` | accepts | induction (`List.rec`) | recursive (`tail`) |
| `MyNat`, `Tree` | accepts | induction (`T.rec`) | recursive |
| `Bool`, `Option α`, `Prod α β`, `Int`, `Pt` | accepts | case analysis (`T.casesOn`) | no recursive field |
| `BitVec w` | accepts (`toFin : Fin (2 ^ w)` is data) | case analysis (`BitVec.casesOn`) | not recursive; its registered induction `BitVec.cons_induction` has two targets, so not the shape |
| `Std.ExtDHashMap α β` | accepts (a `Quotient` field) | case analysis and induction | not recursive; the exception: `casesOn` gives `mk' q`, the registered `inductionOn` gives `ExtDHashMap.mk a` |
| `Std.ExtDTreeMap α β cmp` | accepts | case analysis (`ExtDTreeMap.inductionOn`, registered for both) | not recursive |
| `Fin n`, `Vector α n`, `Subtype p` | **rejects** (3) | none | a field is a proof |
| `Decidable p` | **rejects** (3) | none | `h : decide.Reflects p` is a proof |
| reflexive types (`mk : (Nat → W) → W`) | **rejects** (3) | none | a field of function type |
| `PUnit` | **rejects** (1) | none | in `Sort u` |
| indexed, mutual or nested types | **rejects** (2) | none | |

(`Std.PlausibleIterStep`, whose cases eliminator is registered, is not an inductive type, so it is never a candidate.
The two `Std` maps have function-typed parameters; if their types do not compile, as SPEC 2.4 may refuse, the binder
is not a candidate in practice.) **Recorded for later (6.9):** `Fin`, `Subtype` and `Vector`, by turning a field that
is a proof into a case hypothesis of β, as 9b does.

**One rule per candidate (6.9's fix 2).** Each candidate gets:
- **structural induction** with the default induction eliminator, if T has a recursive field;
- **case analysis** with the default cases eliminator, if it has none;
- **both**, only if both default eliminators have the shape and their case terms differ (constructor by constructor,
  up to renaming of the fields). This is checked by the compiler for each type, not listed by hand.

*The cover argument for a recursive type.* Let e_c be the case analysis and e_i the induction on (g, b), with the same
case terms. Take a proof that applies e_c at α. Replace that node's clause by e_i: the same case children, each
re-entering g with the same substituted slot t_j, the same fresh eigenvariables and the same re-introduced binders,
and the same subtrees. The induction hypotheses are introduced at β and never used, which the class allows. The node
count is unchanged, so the proof is at the same N. In the encoding the model differs only in cl(α, ·), the case
indices of y and the zc of the children; sb's condition is the same for both (clause 3), and the bounds are the same
(cs = 1 + number of cases, d(j) = b(e) + 1). So e_c is covered by e_i in 9a-4's sense, and leaving it out loses no
proof. For a type with no recursive field e_c and e_i have the same children and differ only in the eliminator's
name, so one of them covers the other; case analysis is kept. When the case terms differ (`Std.ExtDHashMap`) neither
covers the other: the children's substituted slots differ, so both are kept.

*The check of case terms per accepted type,* on 4.36.0: `Nat` `0` and `n + 1` for both (`Nat.casesAuxOn`,
`Nat.recAux`); every type without a registered eliminator uses `T.rec` and `T.casesOn`, whose minors both conclude
`motive (ctor ps fields)`, so the case terms agree; `BitVec`'s registered induction is not of the shape, so only its
`casesOn` counts; `Std.ExtDTreeMap` has one registered eliminator for both; `Std.ExtDHashMap` differs, as above.

The literals of 9b are reused: r(α, β), rs(β), zc(β, j). One new literal per node and candidate:
- sb(β, b): b's slot at β holds a substituted term (a term set by re-entry, not an eigenvariable).

**The proof class (SPEC 2.2, extended).** A node solves an instance of a proposition position g: the target under
the values of g's frame, with a context of hypotheses and eigenvariables. A node α in g may apply the case analysis
or the induction on a candidate (g, b) **if b's value at α is an eigenvariable**, introduced when a node entered g,
or when a node re-entered g at a binder before b. For each case j of the eliminator there is a *case child* β that
**re-enters g**:
- a binder before b, and every variable of env(g), keeps α's value;
- b's value is t_j over fresh eigenvariables f₁ … f_m introduced at β;
- every data binder after b gets a fresh eigenvariable introduced at β, and every Prop binder after b (with the
  clauses made from it) is introduced again at β, with β's values;
- for the induction, β also introduces one induction hypothesis per recursive field f: the clause
  `∀ (data binders after b), (Prop binders after b) → target`, with b's value f, and α's values before b.

α's eigenvariables and hypotheses stay in β's context, as in the Lean term. Scope is extended: an eigenvariable
introduced at β (a field or a binder after b) may occur only in values of clause variables at nodes of β's subtree. A
node's context is everything introduced on its path: so for a clause c of g with pos(c) = i, a node δ may use the
instance introduced by any γ on its path (δ included) that solves g and entered g, or re-entered it at a binder
before xᵢ. An induction hypothesis or a re-introduced clause that does not compile is absent, with a note. The size
is still the number of nodes, the induction node counting 1.

In Lean, with αs the values at α:
`elim (motive := fun b => ∀ (binders after b), target[before := αs]) minor₁ … minor_k b(α) (after-b values at α)
(proofs of the after-b Prop binders at α)`, with `minor_j := fun fields ihs => fun (after binders) => body(β_j)`.

**Where a rule applies: the literal sb.** Its clauses, for each node β and candidate (g, b):
1. zc(β, j) ⇒ sb(β, b), for each re-entry position j of a rule on (g, b);
2. r(α, β) ∧ sb(α, b) ⇒ sb(β, b) ∨ ⋁ zc(β, j') over the re-entry positions j' of rules on (g, b') with b' before b;
3. cl(α, e) ⇒ ¬sb(α, b), for each induction clause e on (g, b).

Nothing forces sb true at an entering node or at a re-entry below b. In the model from a proof sb has its meaning
(substituted), so 1–3 hold (completeness). In any model, by induction along the path from the node that entered g,
a slot that holds a substituted term has sb true: it was set by a re-entry at b (clause 1), and every later step
from α to its case child β either keeps b's value (a 9b resume, or a re-entry at a binder after b, which links b's
slot: clause 2) or re-enters before b, which gives b a fresh eigenvariable. So by 3 a rule never applies to a
substituted slot (soundness, for the class). sb is allocated only for candidates, so with `induction` off nothing
changes.

**The encoding, family by family.** The model from a proof is built as in 9b: number breadth first; give each node
its cl and gp (gp = g for a case child); set y, zc, r and rs to their meanings; for u see 6.3 below; label every
object by its value.

- **6.1 node assignment.** Unchanged. sb is in no at-most-one group.
- **6.2 tree shape.** As 9b. An induction clause's case indices are required children; cl(α, e) ∧ y(α, β, k) ⇒
  r(α, β) ∧ zc(β, j); the resume clause r(α, β) ∧ gp(α, g) ⇒ gp(β, g) gives β g. No new clause.
- **6.3 context.**
  - Global clauses and built-in rules: unchanged (a built-in rule at β reads β's own goal slots, 9b's fix 2).
  - **Which introducer u may name** (the question of step 4). For a non-built-in clause c local to g:
    u(δ, γ) ∧ cl(δ, c) ⇒ ¬rs(γ) ∨ ⋁ zc(γ, j), over the re-entry positions j of rules on (g, b) with b before x_{pos(c)}.
    With no position (a generated rule local to the root), the disjunction is empty: 9b's clause. So when both α (or
    the node that entered g above it) and β introduce c, **u may name either**: an entering node, or a re-entry child
    whose candidate precedes c's binder. It may not name a 9b resume child, nor a re-entry child at or after c's
    binder (that child re-introduced nothing for c).
    - *No proof is lost:* in a proof of the class, δ uses the instance introduced by some γ on its path that entered g
      or re-entered it before c's binder; the model sets u(δ, γ), and γ satisfies the clause.
    - *No false proof:* in a model, the γ named satisfies the clause, so it is an ancestor of δ (u ⇒ anc), it solves
      g (6.3's existing clause u ∧ cl ⇒ gp(γ, g)), and it introduced a Lean hypothesis for x_{pos(c)}: by entering, or
      in the minor's binders after b. The introducer links copy γ's slots, which hold the values of that hypothesis's
      type (6.6 below), so the instance used is exactly the type of that free variable. Both choices are real
      hypotheses in scope at δ; they differ when b's value differs (α's `h : x < n` and β's `h : x < k + 1`), and both
      are used by Lean proofs, so neither may be dropped.
  - Induction hypotheses are local to their case position as 9b's case hypotheses are: cl(δ, h) ⇒ ⋁ u(δ, γ), and
    u(δ, γ) ∧ cl(δ, h) ⇒ zc(γ, j). They are usable only in β's subtree.
- **6.4 matching, 6.5 decomposition.** An induction clause has no head and no variables: only the kind filter, and
  it matches only g (`c ▷ g'` only for g' = g). The case term objects (6.6) join decomposition like any rigid
  object.
- **6.6 links: re-entry with substitution.** For a re-entry child β of α, case j on (g, b):
  - *before b:* the resume link r(α, β) ∧ gp(α, g) ⇒ L(β, goal, v) = L(α, goal, v) holds for v in env(g) and the own
    binders before b; eigenvariable slots always linked, as in 9b;
  - *b and after b:* the resume link gets the extra condition ¬zc(β, j'), for every re-entry position j' on (g, b')
    with v = b' or v after b'. So a 9b resume child (no zc of a re-entry position) and a re-entry child at a later
    binder still link v, and a re-entry child at or before v does not;
  - *the substituted slot:* zc(β, j) ⇒ L(β, goal, b) = L(t_j at β). t_j at β is a per-node template object (as
    a data value of 6.9 is), active under zc(β, j), whose variables are β's goal slots (the fields, and the
    variables before b in the parameters). Its non-variable positions are rigid objects of β;
  - *the fields and the binders after b:* see 6.7;
  - introducer links: unchanged. For an induction hypothesis, its environment is the variables before b and the
    field f; at β these are linked from α and set by zc. For a re-introduced clause, γ = β's slots.
  - Completeness: each link equates two copies of one value of the proof's instance. Soundness: β's target and the
    targets of the clauses it introduces are exactly `motive t_j`, opened.
- **6.7 eigenvariables, scope and escape.**
  - Entering: gp(β, g) ∧ ¬rs(β) ⇒ L(β, goal, x) = code(β, x), as in 9b.
  - Re-entry: zc(β, j) ⇒ L(β, goal, x) = code(β, x) for every data binder x after b; the same code an entering node
    gets (β enters nothing else: one goal). Fields: zc(β, j) ⇒ L(β, goal, fᵢ) = code(β, fᵢ), case eigenvariables
    as in 9b. All codes are distinct (1 + β·|E| + i, case eigenvariables last).
  - Occurs check, escape propagation and scope: unchanged. A code introduced at β has esc {β}, so it appears only in
    clause values at nodes of β's subtree. It cannot reach a target outside β's subtree either: 9b's induction on
    node order still holds, since a re-entry child's slots are its parent's (before b), its own codes (after b), or t_j
    over its own codes (b), so esc ⊆ β's ancestors and β.
  - The **fresh** eigenvariables are what makes the induction hypothesis a generalisation: an IH clause variable at δ
    can take any value in scope at δ, including β's fresh codes or α's values.
- **6.8 groundness and typing.**
  - Candidates: as 9b, plus the rigid objects of t_j at β (activation zc(β, j)) and the fields' slots. g's eigenvariable
    slots at a re-entry child stay candidates (activation gp): each is defined (linked, set by zc, or a code), so a
    candidate's label is always the label of a term in scope.
  - The fields get type templates from the eliminator's minor; a data binder after b keeps its template, whose
    variables are β's slots, so its type at β has b := t_j (dependent binders included).
  - Induction hypotheses are compiled from Lean expressions, so their variables' types come with them.
- **Refinements (6.10).**
  - Symmetry breaking, pair and candidate pruning, ladder: unchanged.
  - Frame pruning: below(j) contains b, the binders after b and their type variables, and the variables of t_j.
  - Exclusive pairs: zc is in no group, so no new pair is skipped.
  - Rank width: rt also counts the largest rigid count of a case term t_j (with its type templates), since a re-entry
    child's active rigid objects include them.

**Node bounds (6.10.1) over re-entry edges, weak.**
- An induction clause e on (g, b) matches g only, so b(e) = max(d(g), 0), and every case position gets
  d(j) = b(e) + 1 (9b's dz).
- cs(e) = 1 + (number of cases); s(g) ≤ cs(e) for each live e.
- An induction hypothesis has scope term e(h) = d(j); its premises get d = b(h) + 1 as for any clause. A
  re-introduced clause of g keeps e(c) = d(g).
- Why they hold in every model:
  - A node solving g, entering or re-entering, is at depth ≥ d(g): a re-entry child is deeper than its parent,
    which solves g.
  - A re-entry child of j has depth ≥ b(e) + 1 = d(j), and so does every introducer of an induction hypothesis of j.
  - The subtree of a node applying e has at least 1 node per case child plus itself. A re-entry child's subtree applies
    some c′ ▷ g, so it has at least cs(c′) ≥ s(g) nodes; s does not depend on the instance.
  - Indices in a subtree are distinct and in [α, N), so α + s ≤ N. The early exit is unchanged.
- Re-entry makes g reachable from itself, but d is a shortest-path fixpoint and the self edge adds 1, so it never
  lowers d(g). s has no cycle through e, since cs(e) does not read s(g) (the weak bound). The check on models is
  `checkBounds` on every decoded proof, and every zc of a re-entry edge live, in the tests and differentials.

**The decoder's term.** At node α applying e on (g, b), whose case children are β₁ … β_k:
1. The values at α of g's frame: the decoder keeps, per node in g, the expression of each own binder. An entering
   node's are its fvars; a 9b resume child's are its parent's; a re-entry child's are its parent's before b, t_j over
   its field fvars for b, and its own fvars after b. b's value at α is an fvar (by sb, in the class).
2. The motive: g's statement `∀ x₁ … xₙ, T`, instantiated by α's values before b, gives `∀ x_b, ∀ (after), T`;
   the motive is `fun x_b => ∀ (after), T`. It is the static motive of compile time, checked there by type inference
   (6.8, "Motives").
3. The eliminator: the default (registered, else `T.rec`/`T.casesOn`), with fresh universe metavariables, its motive
   level 0; parameters by unification of the major premise's type. The term is `elim motive minors (b at α)` applied
   to α's values of the binders after b, and, for each Prop binder after b, the fvar of its nearest introducer on α's
   path (an entering node, or a re-entry child before it; its instance is α's, by 6.6).
4. Each minor's expected type is `∀ fields, ihs → ∀ (after), target[b := t_j]`. Replay of β_j introduces exactly
   these binders (fields, then IHs, then the binders after b), records the fvars by g's binder index for the binders
   after b and by the case position's index for fields and IHs, and replays β_j's clause on the remaining target.
5. A node δ using a re-introduced clause of x_i with introducer β takes β's fvar for x_i; an induction hypothesis
   with introducer β takes β's IH fvar, opened and projected like any local clause.
6. The kernel checks the whole term.

**Exactness for the class.**
- *Every proof of the class gives a model* (completeness): the model above. Each new clause states a fact of the
  proof: the case children and their zc; b's value and the fresh codes (6.6, 6.7); sb's meaning; u naming a real
  introducer that the 6.3 clause allows; the bounds.
- *Every model decodes to a proof the kernel accepts* (soundness):
  - 6.1, 6.2 and 9b's definitions give a tree whose case children are exactly the minors;
  - sb gives an fvar as the major premise;
  - the links, codes and t_j make every node's instance in the encoding equal to the type of the Lean goal the
    decoder holds there (by induction on the tree: entering, resume and re-entry);
  - the context clauses make every local clause's introducer an ancestor that holds a free variable of the instance
    used;
  - the scope and escape clauses keep each fresh eigenvariable inside its minor's lambda, so the term is well scoped;
  - matching, decomposition and groundness are as before, so every clause application unifies.
- Where the decoder could still reject a model, the cause is a bug, not the class: the four mutation checks
  (b linked instead of set; the IH with b for its field; α's codes for β's; sb dropped) must each give mismatches or
  a decoder rejection.

**Size.** New per node: sb for each candidate, and for each re-entry position the codes of the binders after b, the
fields, and t_j's objects. New clauses: the sb clauses (N²·Σ candidates), the conditional resume links (an extra
literal in the existing ones), the substituted-slot link and codes (N·Σ positions·W), and the induction hypotheses as
local clauses (their matching, links and groundness as for any local clause). 6.8's sizes measure them per family.

**Two parts of 6.8 did not hold as written.** Claude Code stopped here (step 4) and reported them. The owner approved
both fixes, fix 2 extended to one rule per candidate, and the `Sigma` question settled in the argument (M9_PLAN
amendment 6.9, 3 December 2026):
1. *The candidate test* accepted types with a proof field (`Fin n`, `Vector α n`, `Subtype`: structures, not indexed
   on 4.36.0), reflexive types (hypothesis `∀ x, motive (f x)`, not `motive k`) and fields of function type, none of
   which the encoding can express. Fix: conditions 3 and 4 of the test above.
2. *Two rules per candidate*: for a type with no recursive field they are twins at the same N, and for a recursive
   type the case analysis is covered by the induction. Fix: one rule per candidate, both only when the case terms
   differ.

Everything else in 6.8 holds as written, with the choices above: the u rule of 6.3 (either introducer), sb for
"where a rule applies", the extra condition on the resume links, t_j as a per-node object, and the weak bounds.

#### Step 5: the build (commit `1f428cd`)

What was built follows the argument above; the names and the places it deviates or adds:
- **Options.** `CompileOptions.induction` (option `solve_by_sat.induction`, or `(induction := b)` last in the call,
  after `(cases := b)`), off by default. Testing only: `solve_by_sat.inductionRaw` (the raw `T.rec` / `T.casesOn` in
  place of the registered eliminators, for M9_DESIGN 5.4's test) and `solve_by_sat.inductionMutant` (`link`, `ih`,
  `fresh`, `subst`: the four mutations of 6.8; a call under one is marked `mutant` in the outcome log). The encoder's
  mutation switches are `EncodeOptions.reentryLinkMutant`, `reentryFreshMutant`, `substMutant`; the `ih` mutation is
  the compiler's (`CompileOptions.ihMutant`: each induction hypothesis states the goal at b, not at its field).
- **Forest.** `GoalPos.eigPos` and `Clause.hypPos` (the binder order of 6.3, set only with `induction`), `ElimKind.induct`,
  `Clause.induct = some (g, b)`, `CasePos.reentry` (goal, binder, the case term t_j, renv, the term's types),
  `Forest.eigIndex` and `Forest.reentries`; `Forest.check` checks the re-entry positions, and `dropClauses` (9a-4's
  trimming) remaps them.
- **Encoder.** The new family is "14 induction (re-entry, substituted slots)": the substituted slot (b's slot equal to
  t_j under zc), the codes of the binders after b, and the sb clauses. t_j is a rigid object per node with type index
  G + j. The resume links get the extra condition of the argument; family 3 gets the "again" disjunct.
- **Compiler.** `compileInductions` (after the built-ins, per goal position, per binder): the candidate test of 6.9
  (the reason for a rejection goes to `verbose` and `Compiled.inductLeftOut`), the eliminators by `getCustomEliminator?`
  on the target expression (`induction_eliminator`, `cases_eliminator`) else `T.rec` / `T.casesOn`, the static motive
  check, the rule (`{elim}.{binder}`, origin `.induct g i elim`), one case position per alternative, and the induction
  hypotheses (`ih.{b}.{case}.{k}`, origin `.indHyp j k`, local to the case). **Deviation:** a binder whose type is not
  an inductive type at all (a predicate, a type, a function) is not reported by `verbose`; only inductive types the
  test rejects are. Otherwise every goal with a `P : Nat → Prop` binder would print a line per binder.
- **Decoder.** The motive is the statement as the node entered g (`stmtOf`), abstracted at b, instantiated at α's
  values of the binders before b. It is built from the eliminator's own `getElimInfo`. The alternatives are opened
  with `forallMetaTelescope` and their shapes are checked against the case terms. The fields and induction hypotheses
  become the minor's lambda binders.
- **Lean API, checked on 4.36.0.** `Lean.Meta.getCustomEliminator?` takes the targets (expressions), not their types.
  `getElimInfo` gives `motivePos`, `targetsPos` and `altsInfo` (`name`, `numFields`, no positions). `getConstInfoInduct`
  gives `numIndices`, `all`, `isNested`, `isReflexive`. The eliminators are `Nat.rec` / `Nat.casesOn` with the
  registered `Nat.recAux` / `Nat.casesAuxOn`, and `List.rec` / `List.casesOn`.
- **Off-switch.** With `induction` off nothing changes: the 54 encodings and the 20 specs in `rwtrimcases` are
  byte-identical (below).

#### Step 6: the tests

- **Off-switch** (`Test/m9c_offswitch.sh`, in `run_all.sh`): with `induction` off, the 54 encodings
  (`eval/m8b/dimacs_md5.txt`) and the 20 fixed specs at N = 3 in `rwtrimcases` (`iffEq`, `rewrite`, `rewriteTrim`,
  `cases`), against 9b's code (`eval/m9a5/offswitch_md5.txt`, recorded before 9a-5 and unchanged by it, so before any
  9c code): 54 of 54 and 20 of 20 byte-identical.
- **Lean tests** (`Test/M9cLean.lean`, in `run_all.sh`), each at its least N, with the bounds model check, no proof
  at N − 1, and no proof with `induction` off:

  | test | least N |
  | --- | ---: |
  | `∀ n : Nat, n = 0 ∨ ∃ k, n = k + 1` (6.8's case-analysis test, through the induction rule, kept as written) | 6 |
  | `∀ n, P n` from `P 0`, `∀ k, P k → P (k + 1)` (default eliminator `Nat.recAux`) | 4 |
  | a generalised hypothesis: `∀ n m, P n m` from `∀ m, P 0 m` and `∀ k m, P k (m + 1) → P (k + 1) m` | 4 |
  | with `rewrite`: `∀ n, 0 + n = n` from `Nat.add_zero`, `Nat.add_assoc` | 7 |
  | `List`: `∀ l, P l` from `P []`, `∀ a l, P l → P (a :: l)` | 4 |
  | a user type `Tree` (`leaf`, `node : Tree → Tree → Tree`), two hypotheses in one case | 5 |
  | nested induction: `∀ n m, P n m` from `P 0 0`, `∀ m, P 0 m → P 0 (m + 1)`, `∀ n m, P n m → P (n + 1) m` | 7 |
  | 6.9: a type with no recursive field, by case analysis (`Bool.casesOn`) | 3 |

  With the raw `Nat.rec` (`inductionRaw`), `∀ n, P n` has no proof up to N = 6 (its cases are `Nat.zero` and
  `Nat.succ n`, not `0` and `n + 1`). Escape: `(hc : ∀ x : Nat, (∀ n : Nat, n = 0 ∨ n = x) → R) ⊢ R` has no proof up to
  N = 6 (`x` would have to be the case's field). 6.9: a goal over `Fin 2` gets no rule, and `verbose` says
  "no rule on x: the field isLt of Fin.mk is a proof". `#print` shows `Nat.recAux h0 (fun n a => hs n a) n` and
  `Bool.casesOn b h0 h1`.
  **Deviation:** the `List` test is an induction with local hypotheses, not with listed lemmas. `∀ l : List Nat,
  l ++ [] = l` from `List.nil_append`, `List.cons_append`, `Eq.trans` with `rewrite` is proved at N = 6, but its CNF
  has 3.1 million variables and 19.6 million clauses (about 15 minutes), too slow for `run_all`. It was proved once, in a
  probe with the bounds model check (`List.rec` with `List.nil_append` and `Eq.trans(List.cons_append, congruence(IH))`);
  the benchmark's `list_append_nil` is the same goal.
- **Differentials** (`test_m9cdiff 600 4`, `Test/M9cDiff.lean`, in `run_all.sh`). `Reference` is extended with the
  rules: an induction clause applies only at its goal, where its binder holds a variable; a re-entry child takes the
  renv values, the case term for b, fresh values after b, and re-introduces g's hypotheses after b and the case's
  hypotheses. The generator has three data types: a `Nat`-like `N` (`z`, `s`), a `List`-like `L(rT)` with the root's
  type binder `rT` as its parameter (`nil`, `cons`), and `B` (`tt`, `ff`, no recursive field: case analysis). The root
  interleaves data binders and hypotheses. With probability 3/4, H gets clauses for the target's cases on one binder,
  sometimes nested on a second, sometimes with a generalised premise. Result: 600 forests, 3000 comparisons at N from 1
  to 5, 705 provable, **0 mismatches**. 615 proofs use a rule (rule nodes: N 208, L 107, B 318), 110 use an induction
  hypothesis, 18 nest two rules. The bounds model check finds 0 violations.
- **Mutations** (the same forests): b's slot linked instead of substituted, 612 mismatches; the induction hypothesis
  at b itself, 189; the binders after b keeping α's values (6.8's "β's fresh eigenvariables replaced by α's"), 13; a
  rule allowed at a substituted slot, 181 instances whose CNF, required to apply a rule at a re-entry child of the same
  binder, is satisfiable with the mutation and unsatisfiable without it (the decoder rejects such a model: the major
  premise is not a variable).
- **The Lean suite with `induction` off and on** (`Test/m9c_lean.sh`, in `run_all.sh`; 9b's files and
  `Test/M9a5Lean.lean`, with the bounds model check): 217 calls; **no proof lost**, 81 proved at the same least size,
  1 lower, 3 expected failures that became proofs (their expectations in the files unchanged), 120 no proof in both,
  10 other errors in both; no decoder, internal or model-check error. The gains, all in `Test/M9Lean.lean`, are real
  new proofs:
  - `f a = f c` from `a = b`, `b = c` with `rewrite` and `eqTrans := false`, at N = 4 (lines 347, 385);
  - its N = 5 twin at N = 4 (line 350, the one "lower");
  - `P y` from `P x` over `Unit` (line 919, strict selection, no proof up to 8 before) at N = 3, by case analysis on
    `x` and `y`. `Unit` is `PUnit.{1}`, so its level is known and it lies in `Type`; the argument's rejection of `PUnit`
    is of `PUnit.{u}` in `Sort u`.
  The 2 "other outcomes changed" are in `Test/M2.lean` (lines 127, 134). They are the same "not first order" error,
  with the clause variable's number shifted (`f#1` → `f#2`, `f#8` → `f#11`), because the induction pass compiles first.
  This is not a change of outcome.
- **Driver** (`python3 Test/eval_driver.py m9c-selftest`, in `run_all.sh`): the 9c stop rules (`m9c_stop`, with
  `SOLVE_BY_SAT_EVAL_M9C=<expect.jsonl>`, **exit 16**; 15 is the exit of `Test/m9a5_run.py`'s own checks) flag a
  hand-made case of each stop and nothing else, 28 of 28.

#### Step 7: the evaluation's inputs, before any run

- **Harness.** `induction` and `inductionRaw` in `SOLVE_BY_SAT_EVAL_FLAGS`. With `induction`, a run records
  `induct_rules`, `induct_rules_total`, `induct_ihs`, `induct_reentries` and `induct_left_out`, and when proved
  `induct_used`, `ih_used` and `induct_nesting`. 9b's `elim_nesting` now counts only elimination clauses (no
  change without induction). Spec kind `run: "bench2"` imports `Test.MathBench2`, and the sizes setting `rwtrimcasesind`
  is `rwtrimcases` with induction. Scripts: `Test/m9c_setup.py` (inputs, specs), `Test/m9c_run.py` (runs, project,
  sizes, check, status).
- **Group F2's population** (E5's own code on `m7-data`: `report.py` md5 `2eb319c3b889dfb73baa035fb4a98713`, final
  results `944cc58e53ee2b4ce17ee1e83d29bab1`). The same code reproduces E5's 3A-only population (522, 946) and 9b's
  group F (43, 6). Goals whose obstacles all lie in families 3A, 1 and 2, with at least one in family 2:
  - **Tier A: 157** of a population of 2588 (family 2 only: 53; with a family 1 obstacle too: 13);
  - **Tier B: 39** of 1867 (family 2 only: 12; with family 1: 1).

  The sample, up to 100 per tier ranked by the SHA-256 of `"90501:<key>"`, is **Tier A 100, Tier B 39 (all), 139 goals**.
  `eval/m9c/sample_F2.tsv` md5 **`f6261fc50452c36841fcb74f1998ed3c`**. The inputs (`eval/m9c/inputs/MD5SUMS`):
  `final_m7_F2.jsonl` `c402e9456be101d04d7539c2ad9738d6`, `population_F2.json` `361eafce8e000f4c037b3075495932b4`,
  `population_F2.jsonl` `d6fa17e9a9c5de4bb8a99aef0af0dd4d`, `specs_m7_F2.jsonl` `2593c3e9329073f35e2ef2179aef6546`.
- **Specs and expectations:**

  | file | md5 |
  | --- | --- |
  | `specs_B2.jsonl` | `cb54d950f145e45ca7eebf991ba43909` |
  | `specs_F2.jsonl` | `d391c3b4d275da3bcd65563aae09ad26` |
  | `specs_B.jsonl` | `e8878e087e07f65ca3260196fbb072fa` |
  | `specs_R.jsonl` | `2002f1dd3d2bf14db4c7c4b8b9f5d942` |
  | `expect_B2.jsonl` | `fd6acf931b5f2b4736681d1b8aceadf9` |
  | `expect_F2.jsonl` | `9fe1ac8475259cf49fae1dcfbf3d5c5a` |
  | `expect_B.jsonl` | `eb84dbe28412a2ad0b4c74dc93f8fe55` |
  | `expect_R.jsonl` | `8948c35aed6f98801b94508e7a6ac3f6` |

  Group B is 9b's `specs_B.jsonl` and group R 9b's `specs_R.jsonl`. Their references are the records of 9a-5's
  `strict_B` and `strict_R` (this machine, the same limits and cap).
- **Parts**: all at 10 GB, with solver 20 s, N loop 120 s, watchdog 300 s, N from 1 to 10, and `nodeBounds`,
  `exclusivePairs`, `rewriteTrim` on. The settings are 6.8's:

  | part | group | settings | runs |
  | --- | --- | --- | ---: |
  | `B2_off` | B2 | every milestone 9 option off | 40 |
  | `B2_ind` | B2 | `induction` | 40 |
  | `B2_rwc` | B2 | `iffEq`, `rewrite`, `cases` | 40 |
  | `B2_rwci` | B2 | the same with `induction` | 40 |
  | `B2_rwcim` | B2 | the same with `rewriteMiddle` (`typed`) | 40 |
  | `F2` | F2 | `iffEq`, `rewrite`, `cases`, `induction` | 139 |
  | `B` | B | 9b's `B_all` with `induction` | 40 |
  | `R` | R | 9b's setting with `induction` | 400 |

  That is 779 runs. Sizes: `countOnly` at N = 5 for groups R and F2 (539 specs) in `rwtrimcases` and
  `rwtrimcasesind`.

#### Step 7: a harness bug in the first full run, and its fix

The pilot gave 0 stops and a projection of 4.9 h (commit `54ed910`). The full run stopped in its first part, `B2_off`,
after the pilot's 5 goals, with `uncaught exception: unknown constant MyNat.add_z` and the driver's "shard died (exit 1)"
(exit 5). The cause was in the harness, not in the tactic:
- `eval/m9c/bench2.jsonl` copies each goal's H from its `-- H:` line in `Test/MathBench2.lean`;
- for `bench2:mynat_z_add` that is `MyNat.add_z, MyNat.add_s`, which Lean resolves inside `namespace MathBench2`;
- `eval_run`'s `parseSpec` looked names up only by their full name, and a spec that does not parse fails the whole shard.

The pilot's 5 goals did not include this one.

The fix is in `Test/EvalRun.lean`, `parseSpec`, and covers run "bench2" only. Each H name is looked up in the theorem's
namespaces, innermost first, then as written, as Lean resolves it there. For every other run the lookup is unchanged.
Neither the manifest nor its md5 changed, and neither did any input, setting or limit.

The check, a scratch run of all 40 B2 specs with `induction` (not part of the evaluation's data):
- all 40 parse, with 0 stops;
- outcomes: 32 proved, 7 no proof up to N = 10, 1 timeout;
- `mynat_z_add` has no proof up to 10 there, since it needs `rewrite`.

The full run then resumed with the rebuilt `eval_run`: `B2_off` kept its 5 results and ran the other 35.

#### Step 8: the results (`eval/m9c/EVAL9C.md`)

The full run: 779 runs and 1078 size records. It took 7.76 h of driver time for the runs, against the projected 4.9 h:
F2 took 2.77 h, but R took 4.05 h against its projected 2.16 h. The sizes took 1.77 h. `python3 Test/m9c_run.py check`:
1857 records, **0 stops**. Every crash is an oom at the 10 GB cap: 8 in F2, and 2 in R (9a-5's strict_R had 1).
`eval/m9c/report.py` writes `EVAL9C.md` from the data files alone, with a data guard. It regenerates byte-identically,
twice and under `PYTHONHASHSEED` 0 and 1.

- **Group B2** (40 goals), proved:
  - with every milestone 9 option off: 0;
  - with `induction`: 32;
  - with `iffEq`, `rewrite` and `cases`: 1;
  - with those and `induction`: 37;
  - with those, `induction` and `rewriteMiddle`: 36.
- **B2 against the hand count.** Every proof with `induction` alone is at its hand count. With `rewrite`, `cases` and
  `induction`, 36 are at it and 1 is above it: `cases_bool_not_not`, N = 9 against 7. None is below.
- **B2 not proved with every option on.** Timeouts:
  - `list_append_nil` and `list_mem_append_right`, in every setting;
  - `list_nil_or_cons`, proved at N = 7 with `induction` alone;
  - `tree_leaf_or_node`, with `rewriteMiddle` only.
- **B2 rules.** The proofs used 28 induction and 8 case-analysis rule nodes, and 26 induction hypotheses. No proof
  nests two rules on one branch.
- **Group F2** (139: Tier A 100, Tier B 39): **0 proved**, 33 no proof up to 10, 98 timeouts, 8 oom.
  - 123 runs made a rule (226 rules in all).
  - The candidate test left out 87 binders. Each had a field that is a proof or a function: `beq`, `size_toArray`,
    `hash`, …
- **Group B** against 9a-5's strict_B: 27 proved, against 29.
  - Lost to timeouts: `div_mul_left` and `div_mul_right`, both at N = 6.
  - Nothing was gained, and no proof uses an induction rule.
- **Group R** against 9a-5's strict_R: 191 proved, against 196.
  - Lost to timeouts: `Nat.add_right_comm`, `UInt8.lt_of_le_of_ne` (A and B), `cooper_left_split_dvd/46` and
    `le_norm_tight_expr/22`.
  - Nothing was gained, and no proof uses an induction rule.
  - The other 191 were proved at the same N.
- **Sizes at N = 5** (countOnly; `rwtrimcases` against `rwtrimcasesind`), measured in both settings for every spec:
  - group R: 1.900 times the clauses pooled, median 1.212 per spec;
  - group F2: 1.479 pooled, median 1.239.
  - Most of the added clauses are in family 5 (decomposition, ×2.01 in R) and family 8 (groundness). Families 12 and
    13 grow 26 to 39 times, since every case child is a case position. Family 14 itself is 0.52 M clauses in R and
    0.14 M in F2.

#### Step 9: a test that no longer built, and its fix

The first end record (`eval/m9c/run_all_end_fail1.log`) stopped after 43 s with run_all's exit status 1:
`Test/M9bDiff.lean:186:2: Missing cases: ElimKind.induct`.
- The 9c build (`1f428cd`) added the constructor `ElimKind.induct`, and 9b's differential test matches on `ElimKind`
  exhaustively (`kindIdx`).
- So `test_m9bdiff` did not build from `1f428cd` on. Step 6 ran the 9c tests one by one and did not run the whole of
  `run_all.sh` after the build, which is how this was missed.

The fix gives `.induct` its own counter in `kindIdx` and makes the differential require that count to be 0, since 9b's
forests have no induction clause. The test is stricter, not weaker. `test_m9bdiff 600 4` then passes with exactly 9b's
numbers, as 9a-5's end record also has them:
- 3000 comparisons, 588 provable, 251 proofs with an elimination clause (Or.elim 21, Exists.elim 90, False.elim 283),
  73 nesting two, 0 mismatches, 0 induction nodes;
- the mutations give 549, 71, 45 and 197 (base 0).

The end record was then run again.

Regression: `Test/run_all.sh`, milestones 0 to 9c, exit status 0 (`eval/m9c/run_all_end.log`): started 2026-12-04
06:18:04, ended 13:55:07, 457 min, tree `10de43a` (clean). No test failed, and none was weakened or deleted. The only
change to an earlier test is the stricter `kindIdx` of `Test/M9bDiff.lean` (step 9, above).

### 9c-2: listed induction principles and types with proof fields (M9_PLAN 6.10; 4 December 2026)

**Start.** On `m9` at `46890bb` (9c's end record, `run_all` exit 0 at `10de43a`), on the new machine. M9_PLAN.md with
amendment 6.10 and the new status line has md5 `fd551f25a85b22df947ca6909f0879ea`, as required (commit `ac34c6d`);
M9_DESIGN.md is unchanged (`6c59a2447dc8b4fe1ab45ef862dcec8d`).

#### Step 2: the benchmark extension, committed before any 9c-2 code

`Test/MathBench3.lean`, 24 theorems in namespace `MathBench3`, 8 per area:
- **strong induction** on `Nat`: 7 with `Nat.strongRecOn`, 1 with `Nat.caseStrongRecOn`;
- **listed principles**: principles defined in the file, `NatInd.twoStep` (2 goals), `NatInd.parity` (2),
  `NatInd.posInd` (a premise that is not the motive, `0 < n`), `Bag.induct` (induction on the structure
  `Bag` with one field `toList : List Nat`, through its constructor), `Bag.inductionOn` (an `inductionOn`-shaped principle
  through the definition `Bag.ofList`), and core's `Fin.induction`;
- **proof fields**: `Fin` (4 goals, one with case analysis on two binders), `Subtype` (2), `Vector` (2, one by rewriting
  with `size_toArray`). Their `U` is empty: the rule is 9c's default case analysis, which `inductionProofFields` allows.

The principles of the file are proved there (by `induction` on a strengthened statement or on the field); each goal's
proof uses only `intro`, `induction … using`, `cases`, `exact` and `rw`, with no `simp`, `omega` or `decide`. It
compiles on 4.36.0 with no warning, and every name was checked there. Labels: `induction` 22, `induction+cases` 1
(`strong_cases`, an `Or.elim` inside the strong step), `induction+rewrite` 1 (`vector_rewrite`). Hand counts from 2 to 8.

Above each theorem a comment gives H, U (the listed principles), the label and the hand count with its breakdown,
counted as in 9c's benchmark: the rule node 1, each case child 1 for its clause, and 1 for every other node (a lemma, a
local hypothesis, an induction hypothesis, a case hypothesis from a principle's premise or a proof field, a generated
rule). `Test/m9c2_bench_manifest.py` (9c's script, extended) writes `eval/m9c2/bench3.jsonl` (key `bench3:<name>`, `thm`,
area, statement as written, H, U, label, count, breakdown) and checks mechanically:
- U is exactly the principles the proof names after `using`;
- H is exactly the qualified constants the proof names, less those principles, `Or.inl`, `Or.inr`, `False.elim` and the
  constructors `Bag.mk`, `Fin.mk`, `Subtype.mk`, `Vector.mk`;
- every count is the sum of its breakdown's top-level terms, and at most 10.

`Test.MathBench3` is added to the `EvalLib` roots of `lakefile.toml` and to `run_all.sh`'s build line. md5 (commit
`1e3e103`, the two files on their own):
- `Test/MathBench3.lean` `554a4e005c54eb950f5fa11335f81c62`
- `eval/m9c2/bench3.jsonl` `64746fbd564b94ae02a712d9f07942ba`

`solve_by_sat` has not been run on them.

#### Step 3: the principles, checked against the toolchain

**Names on 4.36.0.** The strong induction principle for `Nat` is `Nat.strongRecOn`; `Nat.strongRec`, `Nat.strongInductionOn`
and `Nat.strongRecOn'` do not exist, and `Nat.caseStrongRecOn` does. **`Nat.le_induction` does not exist in core or Std on
4.36.0** (it is Mathlib's), nor does `Nat.twoStepInduction`. The rejection test of 6.10 uses core's `Nat.mod.inductionOn`
(motive `Nat → Nat → Sort u`) and a principle shaped like `Nat.le_induction`, defined in the test file.

**6.10's shape test, as built** (the reason in quotes is what `verbose` prints). The constant's type is opened with
`forallTelescope` (no reduction) into its arguments and its conclusion:
1. the conclusion is `motive x` with `motive` and `x` arguments ("its conclusion is not `motive x`…"), and `motive`'s type
   has exactly one binder ("the motive takes k arguments, not one");
2. the motive's codomain is `Prop` or `Sort u` with `u` a universe parameter (set to 0), its domain `D` is a constant `T`
   applied to arguments, `D` is not a proposition, does not mention `motive`, and is the type of `x`;
3. every other argument either concludes `motive …` after its own binders (a *minor premise*) or does not mention
   `motive` at all (a *parameter*, instance arguments included); every parameter occurs in `D` ("the argument … is not
   determined by the motive's domain"), so unifying `D` with a binder's type determines it;
4. no minor mentions `x` or another minor;
5. each minor `∀ bs, motive s` (in any order of its binders): `s` does not mention `motive`, and each binder is
   - an *induction hypothesis*: its type mentions `motive`, and it is `∀ zs, Q₁ → … → Q_k → motive t` with `zs`, `Qᵢ`, `t`
     free of `motive` (the motive is applied only to terms, never to itself or under another binder of the motive);
   - a *case hypothesis*: a proposition without `motive`;
   - a *field*: anything else, which must not be a function type or a sort (as 9c's fields) and whose type must not
     mention an earlier case hypothesis.

The argument order is free (`Nat.strongRecOn` has the major premise before its minor, `Std.ExtDTreeMap.inductionOn` the
motive before both).

**The principles named in step 3, and each eliminator among group F2's family 2 obstacles** (`population_F2.jsonl`, the
42 obstacles that are not matchers; the column F2 is the number of goals of the sample / of the population that have it).
Each type is exactly as `ppExpr` prints it on 4.36.0; the verdict is the shape test's (a prototype in a scratch file, the
same code as the build of step 5).

| constant | type | F2 | shape test |
| --- | --- | ---: | --- |
| `Nat.strongRecOn` | `{motive : Nat → Sort u} → (n : Nat) → ((n : Nat) → ((m : Nat) → m < n → motive m) → motive n) → motive n` | 0 / 1 | accepted: T = Nat, 0 parameters, 1 minors (ind: 1 fields, 0 case hypotheses, 1 induction hypotheses) |
| `Nat.caseStrongRecOn` | `{motive : Nat → Sort u} → (a : Nat) → motive 0 → ((n : Nat) → ((m : Nat) → m ≤ n → motive m) → motive n.succ) → motive a` | – | accepted: T = Nat, 0 parameters, 2 minors (zero: 0 fields, 0 case hypotheses, 0 induction hypotheses, ind: 1 fields, 0 case hypotheses, 1 induction hypotheses) |
| `Nat.le_induction` | `-` | – | absent |
| `Std.ExtDTreeMap.inductionOn` | `∀ {α : Type u} {β : α → Type v} {cmp : α → α → Ordering} {motive : Std.ExtDTreeMap α β cmp → Prop} (t : Std.ExtDTreeMap α β cmp), (∀ (a : Std.DTreeMap α β cmp), motive (Std.ExtDTreeMap.mk a)) → motive t` | 13 / 17 | accepted: T = Std.ExtDTreeMap, 3 parameters, 1 minors (mk: 1 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Std.ExtDHashMap.inductionOn` | `∀ {α : Type u} {β : α → Type v} {x : BEq α} {x_1 : Hashable α} {motive : Std.ExtDHashMap α β → Prop} (m : Std.ExtDHashMap α β), (∀ (a : Std.DHashMap α β), motive (Std.ExtDHashMap.mk a)) → motive m` | 8 / 14 | accepted: T = Std.ExtDHashMap, 4 parameters, 1 minors (mk: 1 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Fin.induction` | `{n : Nat} → {motive : Fin (n + 1) → Sort u_1} → motive 0 → ((i : Fin n) → motive i.castSucc → motive i.succ) → (i : Fin (n + 1)) → motive i` | – | accepted: T = Fin, 1 parameters, 2 minors (zero: 0 fields, 0 case hypotheses, 0 induction hypotheses, succ: 1 fields, 0 case hypotheses, 1 induction hypotheses) |
| `Nat.mod.inductionOn` | `{motive : Nat → Nat → Sort u} → (x y : Nat) → ((x y : Nat) → 0 < y ∧ y ≤ x → motive (x - y) y → motive x y) → ((x y : Nat) → ¬(0 < y ∧ y ≤ x) → motive x y) → motive x y` | – | rejected: the motive takes 2 arguments, not one |
| `Nat.div.inductionOn` | `{motive : Nat → Nat → Sort u} → (x y : Nat) → ((x y : Nat) → 0 < y ∧ y ≤ x → motive (x - y) y → motive x y) → ((x y : Nat) → ¬(0 < y ∧ y ≤ x) → motive x y) → motive x y` | – | rejected: the motive takes 2 arguments, not one |
| `MathBench3.NatInd.twoStep` | `∀ {motive : Nat → Prop}, motive 0 → motive 1 → (∀ (n : Nat), motive n → motive (n + 1) → motive (n + 2)) → ∀ (n : Nat), motive n` | – | accepted: T = Nat, 0 parameters, 3 minors (zero: 0 fields, 0 case hypotheses, 0 induction hypotheses, one: 0 fields, 0 case hypotheses, 0 induction hypotheses, step: 1 fields, 0 case hypotheses, 2 induction hypotheses) |
| `MathBench3.NatInd.parity` | `∀ {motive : Nat → Prop}, motive 0 → motive 1 → (∀ (n : Nat), motive n → motive (n + 2)) → ∀ (n : Nat), motive n` | – | accepted: T = Nat, 0 parameters, 3 minors (zero: 0 fields, 0 case hypotheses, 0 induction hypotheses, one: 0 fields, 0 case hypotheses, 0 induction hypotheses, step: 1 fields, 0 case hypotheses, 1 induction hypotheses) |
| `MathBench3.NatInd.posInd` | `∀ {motive : Nat → Prop}, motive 0 → (∀ (n : Nat), 0 < n → motive (n - 1) → motive n) → ∀ (n : Nat), motive n` | – | accepted: T = Nat, 0 parameters, 2 minors (zero: 0 fields, 0 case hypotheses, 0 induction hypotheses, pos: 1 fields, 1 case hypotheses, 1 induction hypotheses) |
| `MathBench3.Bag.induct` | `∀ {motive : MathBench3.Bag → Prop}, motive { toList := [] } → (∀ (a : Nat) (l : List Nat), motive { toList := l } → motive { toList := a :: l }) → ∀ (b : MathBench3.Bag), motive b` | – | accepted: T = MathBench3.Bag, 0 parameters, 2 minors (nil: 0 fields, 0 case hypotheses, 0 induction hypotheses, cons: 2 fields, 0 case hypotheses, 1 induction hypotheses) |
| `MathBench3.Bag.inductionOn` | `∀ {motive : MathBench3.Bag → Prop} (b : MathBench3.Bag), (∀ (l : List Nat), motive (MathBench3.Bag.ofList l)) → motive b` | – | accepted: T = MathBench3.Bag, 0 parameters, 1 minors (ofList: 1 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Array.casesOn` | `{α : Type u} → {motive : Array α → Sort u_1} → (t : Array α) → ((toList : List α) → motive { toList := toList }) → motive t` | 22 / 29 | accepted: T = Array, 1 parameters, 1 minors (mk: 1 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Bool.casesOn` | `{motive : Bool → Sort u} → (t : Bool) → motive false → motive true → motive t` | 5 / 6 | accepted: T = Bool, 0 parameters, 2 minors (false: 0 fields, 0 case hypotheses, 0 induction hypotheses, true: 0 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Bool.rec` | `{motive : Bool → Sort u} → motive false → motive true → (t : Bool) → motive t` | 2 / 2 | accepted: T = Bool, 0 parameters, 2 minors (false: 0 fields, 0 case hypotheses, 0 induction hypotheses, true: 0 fields, 0 case hypotheses, 0 induction hypotheses) |
| `ByteArray.IsValidUTF8.casesOn` | `∀ {b : ByteArray} {motive : b.IsValidUTF8 → Prop} (t : b.IsValidUTF8), (∀ (m : List Char) (hm : b = m.utf8Encode), motive ⋯) → motive t` | 1 / 1 | rejected: the motive's domain b.IsValidUTF8 is a proposition |
| `Fin.casesOn` | `{n : Nat} → {motive : Fin n → Sort u} → (t : Fin n) → ((val : Nat) → (isLt : val < n) → motive ⟨val, isLt⟩) → motive t` | 3 / 3 | accepted: T = Fin, 1 parameters, 1 minors (mk: 1 fields, 1 case hypotheses, 0 induction hypotheses) |
| `Int.casesOn` | `{motive : Int → Sort u} → (t : Int) → ((a : Nat) → motive (Int.ofNat a)) → ((a : Nat) → motive (Int.negSucc a)) → motive t` | 0 / 1 | accepted: T = Int, 0 parameters, 2 minors (ofNat: 1 fields, 0 case hypotheses, 0 induction hypotheses, negSucc: 1 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Lean.Grind.AC.Seq.erase0.induct_unfolding` | `∀ (motive : Grind.AC.Seq → Grind.AC.Seq → Prop), (∀ (x : Grind.AC.Var), motive (Grind.AC.Seq.var x) (Grind.AC.Seq.var x)) → (∀ (x : Grind.AC.Var) (s : Grind.AC.Seq), have s' := s.erase0; (x == 0) = true → motive s s.erase0 → motive (Grind.AC.Seq.cons x s) s') → (∀ (x : Grind.AC.Var) (s : Grind.AC.Seq), have s' := s.erase0; ¬(x == 0) = true → (s' == Grind.AC.Seq.var 0) = true → motive s s.erase0 → motive (Grind.AC.Seq.cons x s) (Grind.AC.Seq.var x)) → (∀ (x : Grind.AC.Var) (s : Grind.AC.Seq), have s' := s.erase0; ¬(x == 0) = true → ¬(s' == Grind.AC.Seq.var 0) = true → motive s s.erase0 → motive (Grind.AC.Seq.cons x s) (Grind.AC.Seq.cons x s')) → ∀ (s : Grind.AC.Seq), motive s s.erase0` | 1 / 1 | rejected: the motive takes 2 arguments, not one |
| `Lean.Grind.AC.Seq.rec` | `{motive : Grind.AC.Seq → Sort u} → ((x : Grind.AC.Var) → motive (Grind.AC.Seq.var x)) → ((x : Grind.AC.Var) → (s : Grind.AC.Seq) → motive s → motive (Grind.AC.Seq.cons x s)) → (t : Grind.AC.Seq) → motive t` | 1 / 1 | accepted: T = Lean.Grind.AC.Seq, 0 parameters, 2 minors (var: 1 fields, 0 case hypotheses, 0 induction hypotheses, cons: 2 fields, 0 case hypotheses, 1 induction hypotheses) |
| `Lean.Grind.CommRing.Poly.mulMon_nc.go.induct_unfolding` | `∀ (k : Int) (m : Grind.CommRing.Mon) (motive : Grind.CommRing.Poly → Grind.CommRing.Poly → Grind.CommRing.Poly → Prop), (∀ (acc : Grind.CommRing.Poly) (k_1 : Int), motive (Grind.CommRing.Poly.num k_1) acc (Grind.CommRing.Poly.insert (k * k_1) m acc)) → (∀ (acc : Grind.CommRing.Poly) (k_1 : Int) (m_1 : Grind.CommRing.Mon) (p : Grind.CommRing.Poly), motive p (Grind.CommRing.Poly.insert (k * k_1) (m.mul_nc m_1) acc) (Grind.CommRing.Poly.mulMon_nc.go k m p (Grind.CommRing.Poly.insert (k * k_1) (m.mul_nc m_1) acc)) → motive (Grind.CommRing.Poly.add k_1 m_1 p) acc (Grind.CommRing.Poly.mulMon_nc.go k m p (Grind.CommRing.Poly.insert (k * k_1) (m.mul_nc m_1) acc))) → ∀ (p acc : Grind.CommRing.Poly), motive p acc (Grind.CommRing.Poly.mulMon_nc.go k m p acc)` | 1 / 1 | rejected: the motive takes 3 arguments, not one |
| `Lean.Grind.Linarith.Poly.denote'.go.induct` | `∀ {α : Type u_1} [inst : Grind.IntModule α] (ctx : Grind.Linarith.Context α) (motive : α → Grind.Linarith.Poly → Prop), (∀ (r : α), motive r Grind.Linarith.Poly.nil) → (∀ (r : α) (v : Grind.Linarith.Var) (p : Grind.Linarith.Poly), motive (r + Grind.Linarith.Var.denote ctx v) p → motive r (Grind.Linarith.Poly.add 1 v p)) → (∀ (r : α) (k : Int) (v : Grind.Linarith.Var) (p : Grind.Linarith.Poly), (k = 1 → False) → motive (r + k • Grind.Linarith.Var.denote ctx v) p → motive r (Grind.Linarith.Poly.add k v p)) → ∀ (r : α) (p : Grind.Linarith.Poly), motive r p` | 0 / 1 | rejected: the motive takes 2 arguments, not one |
| `Lean.Omega.Constraint.casesOn` | `{motive : Omega.Constraint → Sort u} → (t : Omega.Constraint) → ((lowerBound : Omega.LowerBound) → (upperBound : Omega.UpperBound) → motive { lowerBound := lowerBound, upperBound := upperBound }) → motive t` | 0 / 1 | accepted: T = Lean.Omega.Constraint, 0 parameters, 1 minors (mk: 2 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Lean.Omega.LinearCombo.casesOn` | `{motive : Omega.LinearCombo → Sort u} → (t : Omega.LinearCombo) → ((const : Int) → (coeffs : Omega.Coeffs) → motive { const := const, coeffs := coeffs }) → motive t` | 1 / 1 | accepted: T = Lean.Omega.LinearCombo, 0 parameters, 1 minors (mk: 2 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Lean.Syntax.below` | `{motive_1 : Syntax → Sort u} → {motive_2 : Array Syntax → Sort u} → {motive_3 : List Syntax → Sort u} → Syntax → Sort (max 1 u)` | 0 / 1 | rejected: its conclusion is not `motive x` with motive a binder |
| `Lean.Syntax.below_1` | `{motive_1 : Syntax → Sort u} → {motive_2 : Array Syntax → Sort u} → {motive_3 : List Syntax → Sort u} → Array Syntax → Sort (max 1 u)` | 0 / 1 | rejected: its conclusion is not `motive x` with motive a binder |
| `Lean.Syntax.below_2` | `{motive_1 : Syntax → Sort u} → {motive_2 : Array Syntax → Sort u} → {motive_3 : List Syntax → Sort u} → List Syntax → Sort (max 1 u)` | 0 / 1 | rejected: its conclusion is not `motive x` with motive a binder |
| `Lean.Syntax.brecOn_1` | `{motive_1 : Syntax → Sort u} → {motive_2 : Array Syntax → Sort u} → {motive_3 : List Syntax → Sort u} → (t : Array Syntax) → ((t : Syntax) → t.below → motive_1 t) → ((t : Array Syntax) → Syntax.below_1 t → motive_2 t) → ((t : List Syntax) → Syntax.below_2 t → motive_3 t) → motive_2 t` | 0 / 1 | rejected: the argument F_1 mentions the motive but does not conclude it |
| `List.Mem.rec` | `∀ {α : Type u} {a : α} {motive : (a_1 : List α) → List.Mem a a_1 → Prop}, (∀ (as : List α), motive (a :: as) ⋯) → (∀ (b : α) {as : List α} (a_1 : List.Mem a as), motive as a_1 → motive (b :: as) ⋯) → ∀ {a_1 : List α} (t : List.Mem a a_1), motive a_1 t` | 0 / 1 | rejected: the motive takes 2 arguments, not one |
| `List.Perm.rec` | `∀ {α : Type u} {motive : (a a_1 : List α) → a.Perm a_1 → Prop}, motive [] [] ⋯ → (∀ (x : α) {l₁ l₂ : List α} (a : l₁.Perm l₂), motive l₁ l₂ a → motive (x :: l₁) (x :: l₂) ⋯) → (∀ (x y : α) (l : List α), motive (y :: x :: l) (x :: y :: l) ⋯) → (∀ {l₁ l₂ l₃ : List α} (a : l₁.Perm l₂) (a_1 : l₂.Perm l₃), motive l₁ l₂ a → motive l₂ l₃ a_1 → motive l₁ l₃ ⋯) → ∀ {a a_1 : List α} (t : a.Perm a_1), motive a a_1 t` | 1 / 1 | rejected: the motive takes 3 arguments, not one |
| `List.brecOn` | `{α : Type u} → {motive : List α → Sort u_1} → (t : List α) → ((t : List α) → List.below t → motive t) → motive t` | 5 / 7 | rejected: minor F_1: an induction hypothesis does not conclude `motive t` |
| `List.casesOn` | `{α : Type u} → {motive : List α → Sort u_1} → (t : List α) → motive [] → ((head : α) → (tail : List α) → motive (head :: tail)) → motive t` | 2 / 4 | accepted: T = List, 1 parameters, 2 minors (nil: 0 fields, 0 case hypotheses, 0 induction hypotheses, cons: 2 fields, 0 case hypotheses, 0 induction hypotheses) |
| `List.rec` | `{α : Type u} → {motive : List α → Sort u_1} → motive [] → ((head : α) → (tail : List α) → motive tail → motive (head :: tail)) → (t : List α) → motive t` | 1 / 1 | accepted: T = List, 1 parameters, 2 minors (nil: 0 fields, 0 case hypotheses, 0 induction hypotheses, cons: 2 fields, 0 case hypotheses, 1 induction hypotheses) |
| `Nat.brecOn` | `{motive : Nat → Sort u} → (t : Nat) → ((t : Nat) → Nat.below t → motive t) → motive t` | 2 / 3 | rejected: minor F_1: an induction hypothesis does not conclude `motive t` |
| `Option.casesOn` | `{α : Type u} → {motive : Option α → Sort u_1} → (t : Option α) → motive none → ((val : α) → motive (some val)) → motive t` | 10 / 15 | accepted: T = Option, 1 parameters, 2 minors (none: 0 fields, 0 case hypotheses, 0 induction hypotheses, some: 1 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Prod.casesOn` | `{α : Type u} → {β : Type v} → {motive : α × β → Sort u_1} → (t : α × β) → ((fst : α) → (snd : β) → motive (fst, snd)) → motive t` | 2 / 2 | accepted: T = Prod, 2 parameters, 1 minors (mk: 2 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Rat.numDenCasesOn'` | `{C : Rat → Sort u} → (a : Rat) → ((n : Int) → (d : Nat) → d ≠ 0 → C (Rat.divInt n ↑d)) → C a` | 1 / 1 | accepted: T = Rat, 0 parameters, 1 minors (H: 2 fields, 1 case hypotheses, 0 induction hypotheses) |
| `Rat.numDenCasesOn''` | `{C : Rat → Sort u} → (a : Rat) → ((n : Int) → (d : Nat) → (nz : d ≠ 0) → (red : n.natAbs.Coprime d) → C { num := n, den := d, den_nz := nz, reduced := red }) → C a` | 1 / 1 | accepted: T = Rat, 0 parameters, 1 minors (H: 2 fields, 2 case hypotheses, 0 induction hypotheses) |
| `Std.CloseableChannel.Error.casesOn` | `{motive : Std.CloseableChannel.Error → Sort u} → (t : Std.CloseableChannel.Error) → motive Std.CloseableChannel.Error.closed → motive Std.CloseableChannel.Error.alreadyClosed → motive t` | 0 / 1 | accepted: T = Std.CloseableChannel.Error, 0 parameters, 2 minors (closed: 0 fields, 0 case hypotheses, 0 induction hypotheses, alreadyClosed: 0 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Std.ExtDHashMap.inductionOn₂` | `∀ {α : Type u} {β : α → Type v} {x : BEq α} {x_1 : Hashable α} {motive : Std.ExtDHashMap α β → Std.ExtDHashMap α β → Prop} (m₁ m₂ : Std.ExtDHashMap α β), (∀ (a b : Std.DHashMap α β), motive (Std.ExtDHashMap.mk a) (Std.ExtDHashMap.mk b)) → motive m₁ m₂` | 1 / 1 | rejected: the motive takes 2 arguments, not one |
| `Std.ExtDTreeMap.inductionOn₂` | `∀ {α : Type u} {β : α → Type v} {cmp : α → α → Ordering} {motive : Std.ExtDTreeMap α β cmp → Std.ExtDTreeMap α β cmp → Prop} (t₁ t₂ : Std.ExtDTreeMap α β cmp), (∀ (a b : Std.DTreeMap α β cmp), motive (Std.ExtDTreeMap.mk a) (Std.ExtDTreeMap.mk b)) → motive t₁ t₂` | 2 / 3 | rejected: the motive takes 2 arguments, not one |
| `Std.HashSet.casesOn` | `{α : Type u} → [inst : BEq α] → [inst_1 : Hashable α] → {motive : Std.HashSet α → Sort u_1} → (t : Std.HashSet α) → ((inner : Std.HashMap α Unit) → motive { inner := inner }) → motive t` | 0 / 1 | accepted: T = Std.HashSet, 3 parameters, 1 minors (mk: 1 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Std.Iter.IsPlausibleIndirectSuccessorOf.rec` | `∀ {α β : Type w} [inst : Std.Iterator α Id β] {a : Std.Iter β} {motive : (a_1 : Std.Iter β) → a.IsPlausibleIndirectSuccessorOf a_1 → Prop}, motive a ⋯ → (∀ {it' it : Std.Iter β} (h' : a.IsPlausibleIndirectSuccessorOf it') (h : it'.IsPlausibleSuccessorOf it), motive it' h' → motive it ⋯) → ∀ {a_1 : Std.Iter β} (t : a.IsPlausibleIndirectSuccessorOf a_1), motive a_1 t` | 0 / 1 | rejected: the motive takes 2 arguments, not one |
| `Std.IterM.IsPlausibleIndirectSuccessorOf.rec` | `∀ {α β : Type w} {m : Type w → Type w'} [inst : Std.Iterator α m β] {a : Std.IterM m β} {motive : (a_1 : Std.IterM m β) → a.IsPlausibleIndirectSuccessorOf a_1 → Prop}, motive a ⋯ → (∀ {it' it : Std.IterM m β} (h' : a.IsPlausibleIndirectSuccessorOf it') (h : it'.IsPlausibleSuccessorOf it), motive it' h' → motive it ⋯) → ∀ {a_1 : Std.IterM m β} (t : a.IsPlausibleIndirectSuccessorOf a_1), motive a_1 t` | 0 / 1 | rejected: the motive takes 2 arguments, not one |
| `String.Slice.Pattern.Model.IsLongestMatchAtChain.rec` | `∀ {ρ : Type} {pat : ρ} [inst : String.Slice.Pattern.Model.PatternModel pat] {s : String.Slice} {motive : (a a_1 : s.Pos) → String.Slice.Pattern.Model.IsLongestMatchAtChain pat a a_1 → Prop}, (∀ (p : s.Pos), motive p p ⋯) → (∀ (startPos middlePos endPos : s.Pos) (a : String.Slice.Pattern.Model.IsLongestMatchAt pat startPos middlePos) (a_1 : String.Slice.Pattern.Model.IsLongestMatchAtChain pat middlePos endPos), motive middlePos endPos a_1 → motive startPos endPos ⋯) → ∀ {a a_1 : s.Pos} (t : String.Slice.Pattern.Model.IsLongestMatchAtChain pat a a_1), motive a a_1 t` | 2 / 3 | rejected: the motive takes 3 arguments, not one |
| `String.Slice.Pattern.SearchStep.casesOn` | `{s : String.Slice} → {motive : String.Slice.Pattern.SearchStep s → Sort u} → (t : String.Slice.Pattern.SearchStep s) → ((startPos endPos : s.Pos) → motive (String.Slice.Pattern.SearchStep.rejected startPos endPos)) → ((startPos endPos : s.Pos) → motive (String.Slice.Pattern.SearchStep.matched startPos endPos)) → motive t` | 1 / 1 | accepted: T = String.Slice.Pattern.SearchStep, 1 parameters, 2 minors (rejected: 2 fields, 0 case hypotheses, 0 induction hypotheses, matched: 2 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Sum.recOn` | `{α : Type u} → {β : Type v} → {motive : α ⊕ β → Sort u_1} → (t : α ⊕ β) → ((val : α) → motive (Sum.inl val)) → ((val : β) → motive (Sum.inr val)) → motive t` | 0 / 1 | accepted: T = Sum, 2 parameters, 2 minors (inl: 1 fields, 0 case hypotheses, 0 induction hypotheses, inr: 1 fields, 0 case hypotheses, 0 induction hypotheses) |
| `UInt8.casesOn` | `{motive : UInt8 → Sort u} → (t : UInt8) → ((toBitVec : BitVec 8) → motive { toBitVec := toBitVec }) → motive t` | 1 / 1 | accepted: T = UInt8, 0 parameters, 1 minors (ofBitVec: 1 fields, 0 case hypotheses, 0 induction hypotheses) |
| `USize.casesOn` | `{motive : USize → Sort u} → (t : USize) → ((toBitVec : BitVec System.Platform.numBits) → motive { toBitVec := toBitVec }) → motive t` | 1 / 1 | accepted: T = USize, 0 parameters, 1 minors (ofBitVec: 1 fields, 0 case hypotheses, 0 induction hypotheses) |
| `Vector.casesOn` | `{α : Type u} → {n : Nat} → {motive : Vector α n → Sort u_1} → (t : Vector α n) → ((toArray : Array α) → (size_toArray : toArray.size = n) → motive (Vector.mk toArray size_toArray)) → motive t` | 14 / 20 | accepted: T = Vector, 2 parameters, 1 minors (mk: 1 fields, 1 case hypotheses, 0 induction hypotheses) |
| `WellFounded.induction` | `∀ {α : Sort u} {r : α → α → Prop}, WellFounded r → ∀ {C : α → Prop} (a : α), (∀ (x : α), (∀ (y : α), r y x → C y) → C x) → C a` | 1 / 1 | rejected: the motive's domain α is not a constant applied to arguments |

Of the 42 F2 eliminators, **24 pass** and **18 fail**:
- the motive takes 2 or 3 arguments: the functional induction principles (`…induct`, `…induct_unfolding`), the recursors of
  inductive predicates (`List.Mem.rec`, `List.Perm.rec`, `…IsPlausibleIndirectSuccessorOf.rec`,
  `IsLongestMatchAtChain.rec`) and the binary `inductionOn₂` (11);
- `List.brecOn`, `Nat.brecOn`, `Lean.Syntax.brecOn_1`: a minor's binder is `T.below t`, which mentions the motive as an
  argument (3); `Lean.Syntax.below`, `below_1`, `below_2` are not eliminators (their conclusion is a sort) (3);
- `ByteArray.IsValidUTF8.casesOn`: its domain is a proposition (no data binder has that type); `WellFounded.induction`:
  its domain is the variable `α`, and its argument `WellFounded r` is not determined by it.

`Nat.strongRecOn`, `Std.ExtDTreeMap.inductionOn` and `Std.ExtDHashMap.inductionOn` pass, as 6.10 expects. Of the 24 that
pass, the case analyses and recursors of types 9c accepts (`Array`, `Bool`, `List`, `Option`, `Prod`, `Int`, `Sum`, …)
give the same cases as 9c's default rule (question 3 below), and `Fin.casesOn`, `Vector.casesOn`, `Rat.numDenCasesOn'` and
`Rat.numDenCasesOn''` have case hypotheses.

**`Fin`, `Subtype` and `Vector`** (`#print` on 4.36.0; all three are structures, not indexed):

| type | params | constructor | fields | case hypotheses (with `inductionProofFields`) |
| --- | --- | --- | --- | --- |
| `Fin n : Type` | `n : Nat` | `Fin.mk (val : Nat) (isLt : val < n)` | `val` | `isLt : val < n` (mentions the field `val` and the parameter `n`) |
| `Subtype p : Sort (max 1 u)` | `α : Sort u`, `p : α → Prop` | `Subtype.mk (val : α) (property : p val)` | `val` | `property : p val` (an atom whose head is the parameter `p`) |
| `Vector α n : Type u` | `α : Type u`, `n : Nat` | `Vector.mk (toArray : Array α) (size_toArray : toArray.size = n)` | `toArray` | `size_toArray : toArray.size = n` (an equation) |

None is recursive, so 9c's default rule on each is the case analysis `T.casesOn` (no eliminator is registered for
them). Its case term is the constructor applied to the field and the proof, `Fin.mk val isLt`; the compiler compiles
a proof inside a term as the constant `⋆` (`Term.proofSym`, SPEC 4.1's proof irrelevance), so the case term's template
is `Fin.mk val ⋆`, which a hypothesis `∀ v (h : v < n), Q ⟨v, h⟩` (head `Q (Fin.mk v ⋆)`) matches.

#### The argument (6.10), written before any 9c-2 code

The notation is 9c's (a goal position g, its frame, a candidate (g, b), a rule e on it with re-entry positions j, the
literals zc, r, rs, sb). 9c-2 adds two sources of rules and of case hypotheses; it adds no literal, no clause family and
no kind of clause to the encoding. Everything new is made by the compiler as an *induction clause* with re-entry
positions and clauses local to them, which 9c's encoder and decoder already handle; what changes is which rules exist and
what their positions hold.

**Options.** `CompileOptions.inductionUsing : Array Name` (default empty) and `inductionProofFields : Bool` (default
false), both read only with `induction`.

**Which binders (the reading of 6.10's "candidate binder").** A listed principle is tried on every *candidate* (g, b) of
9c: b a data binder of a proposition position g whose type passes 9c's candidate test, extended by
`inductionProofFields` when it is on (below). This is 6.10's wording read with 9c's meaning of "candidate". The shape
test, not the candidate test, is what makes a listed principle's cases expressible, so the candidate test only limits
where it is tried. (In this benchmark it changes nothing: `Fin.induction` is on `Fin (n + 1)`, which is a candidate with
`inductionProofFields` on, as it is in every setting that lists it. In F2 the listed principles' types are all candidates
with `inductionProofFields` on.)

**The candidate test with `inductionProofFields`.** 9c's test (6.8 with 6.9's fix 1) with condition 3 replaced: every
constructor field is either data (not a proposition, not a `∀`, as before) or a proposition; a data field's type does not
mention an earlier propositional field (a proof); `isReflexive` is false. Conditions 1, 2, 4 and 5 are unchanged, so
reflexive types, fields of function type, indexed, mutual and nested types stay out. With the option off, condition 3 is
9c's, word for word in the code. The eliminators are 9c's (registered, else `T.rec` / `T.casesOn`), and so is 6.9's
fix 2 (case analysis for a type with no recursive field). What changes is the reading of a minor premise: a binder that is
a proposition without `motive` is a **case hypothesis**, not a field. So `Fin.casesOn`'s minor `(val : Nat) → (isLt : val
< n) → motive ⟨val, isLt⟩` has the field `val`, the case hypothesis `isLt`, and the case term `Fin.mk val ⋆`.

**Listed principles: acceptance and the rule.**
- *Acceptance* is the shape test of step 3, run once per listed constant, before any binder. A constant that fails is
  rejected with its reason (`verbose`, and `Compiled.inductLeftOut`); an unknown name is an error of the call, as an unknown
  H name is.
- *Per candidate (g, b)*, for each accepted p, in the order of the list: the compiler opens p's type with metavariables
  (fresh universe metavariables, the motive's universe set to 0), unifies its major premise with b's free variable
  (question 1), assigns the motive `fun x_b => ∀ (binders after b), target` as 9c does, and runs 9c's static motive check
  (the application is type-correct and has type `∀ x_b, …`). If the unification fails, or leaves a parameter or a universe
  undetermined, or the motive check fails, p gives no rule on b and `verbose` says why ("no rule p on b: …").
- *The rule* is one induction clause e (no head, no variables, no premises; it matches g only), origin
  `.induct g i p`, with one re-entry position j per minor premise, in the order of p's arguments. For minor j,
  `∀ bs, motive s_j`, with fields ys, case hypotheses and induction hypotheses read as in the shape test:
  - **fields**: fresh static names (as 9c's fields), the case position's eigenvariables, with the types of the minor;
  - **case term**: s_j, over the fields and the parameters, with every proof inside it compiled as `⋆`. **s_j may be a
    bare field** (`Nat.strongRecOn`'s minor concludes `motive n`): then b's slot at the case child holds that field's
    fresh code;
  - **case hypotheses**: each binder that is a proposition without `motive` becomes a clause local to j (origin
    `.minorHyp j k`, k its position in the minor), compiled from its type like 9b's case hypotheses (its split paths;
    with `cases`, the elimination clauses made from it);
  - **induction hypotheses**: each binder `∀ zs, Q₁ → … → Q_k → motive t`, with the motive assigned, is the statement
    `∀ zs, Q₁ → … → Q_k → ∀ (binders after b), target[before b := α's values, b := t]` (`instantiateMVars` beta-reduces
    the motive's applications). It is compiled as a clause local to j (origin `.indHyp j k`, as 9c's), so its clause
    variables are the `zs` and the data binders after b, and its premises the `Qᵢ` and the Prop binders after b, as
    6.10 says. For 9c's `motive f` this is exactly 9c's induction hypothesis.
  - A case hypothesis or induction hypothesis that does not compile is left out with a note, as 9b and 9c leave them out.
- **The default rules** are made exactly as in 9c, before the listed ones. With `inductionUsing` empty and
  `inductionProofFields` off, the compiler runs 9c's code path unchanged (the same calls in the same order, so the same
  fresh names), and the CNF is 9c's.

**Question 1: how a principle's parameters and instances are determined.** By unification only, never by synthesis:
p's arguments other than the motive and the minors are metavariables after opening; the major premise's metavariable is
unified with b (`isDefEq`), which unifies its type `D[params]` with b's type and assigns the parameters, instance
arguments included, to the subterms of b's type. The shape test guarantees that every parameter occurs in D; after the
unification the compiler requires each parameter to be assigned, with no metavariable left, and every universe
metavariable other than the motive's to be assigned. Otherwise the principle is not used for this binder ("the parameter
x of p is not determined by the type of b"). The case terms, case hypotheses and induction hypotheses are read after this
unification, so they are over b's own parameters (the variables of env(g) and g's binders before b). The decoder repeats
the same unification at the node α that applies e, with b's free variable there: its type is the binder's type under α's
values before b, which is the compile-time type with the same variables (6.6 links those slots), so the parameters are
the same terms.

**Question 2: the frame of a case hypothesis.** A case hypothesis of j is compiled in the frame of 9c's induction
hypotheses: Env = env(g), g's eigenvariables before b (`renv`), and all the fields of j. Each field is a static variable
with its type template; a case hypothesis may mention a field introduced before it in the minor (a later one is out of
scope in the telescope), and the parameters. At the case child β (zc(β, j)):
- the fields' slots hold β's fresh codes (6.7 of 9c: zc(β, j) ⇒ L(β, goal, fᵢ) = code(β, fᵢ)), and the slots of `renv`
  hold α's values (the resume links of 6.6, kept for the binders before b);
- the clause is local to j, so δ may use it only with an introducer γ with zc(γ, j) (9c's 6.3: cl(δ, h) ⇒ ⋁ u(δ, γ),
  u(δ, γ) ∧ cl(δ, h) ⇒ zc(γ, j)), and its introducer link copies γ's slots for its Env.

So the instance used is the case hypothesis's type at β, `val < n` with `val` β's fresh eigenvariable, which is exactly
the type of the minor's free variable the decoder introduces at β (its fields are introduced first, in the minor's
order). A data field whose type mentions a case hypothesis is rejected (shape test, candidate test), so no field's type
needs a proof's value.

**Question 3: can a listed principle and 9c's default rule on the same binder cover each other?** Yes, often: on F2 most
listed principles are the default eliminator itself or a twin (`Array.casesOn`, `Option.casesOn`, `Bool.rec` against
`Bool.casesOn`, `Std.ExtDTreeMap.inductionOn`, `Fin.casesOn` with `inductionProofFields`). *Cover* (9a-4's sense,
as fix 2 of 6.9): for two rules e, e′ on the same candidate (g, b), e covers e′ if they have the same number of cases and,
case by case in order, (i) the minors' binders other than induction hypotheses (fields and case hypotheses, in order) have the same types,
(ii) the case terms are the same, both abstracted over those binders (`Expr.eqv`, so up to renaming of the fields and of
the case hypotheses), and (iii) every induction hypothesis of e′'s case, abstracted the same way, is one of e's case's.
Then:
- *no proof is lost when e′ is left out:* take a proof that applies e′ at α; apply e there instead. Its case children
  re-enter g with the same substituted slot (ii), the same fresh fields with the same types (i), the same re-introduced
  binders, the same case hypotheses (i) and every induction hypothesis the subtree uses (iii); the subtrees are unchanged
  and e's extra hypotheses are unused, which the class allows. The node count is the same, so the proof is at the same N.
  In the encoding only cl(α, ·), the case indices and zc differ; sb and the bounds are the same (cs = 1 + number of cases,
  d(j) = b(e) + 1);
- *what is left out:* a rule e′ covered by a rule kept before it, in the order 9c's default rules, then the listed
  principles in the order of the list. So of two twins the first is kept, and a rule that covers but is not covered is
  never left out. Rules on the same binder that differ in a case term or a field (`Nat.strongRecOn` against
  `Nat.recAux`; `Nat.caseStrongRecOn`; `NatInd.twoStep`) are all kept. A rule left out is listed by `verbose` ("p on b is
  left out: covered by q").
- 9c's own choice between its two default eliminators (6.9's fix 2) is unchanged.

The check is static, per candidate, at compile time; it compares Lean expressions after the motive is assigned, so it
needs no hand list.

**The proof class (9c's, extended).** A node α in g may apply a rule e on (g, b), from a listed principle or a default
eliminator, **if b's value at α is an eigenvariable introduced when a node entered g, or when a node re-entered g at a
binder before b** (9c, unchanged). For each minor j of e, the case child β re-enters g:
- the binders before b and env(g) keep α's values; b's value is s_j over fresh eigenvariables (the fields) introduced at
  β; the data binders after b get fresh eigenvariables, and the Prop binders after b are introduced again (9c);
- β introduces its case hypotheses (the minor's propositions without the motive, over its fields and the parameters) and
  its induction hypotheses `∀ zs, Q⃗ → ∀ (after b), (Prop binders after b) → target[b := t]`, with α's values before b.

The size is the number of nodes, the rule node counting 1. **A rule on b never applies at a case child of a rule on b, nor
below it until a node re-enters g before b**, even when s_j is a bare field: b's value there was introduced by a re-entry
at b, not before it. This is 9c's class, and it is what Lean allows: the induction hypotheses at β mention the field
that is b's value, and the motive `fun x_b => ∀ (after b), target` does not abstract them, so a second rule on that
field would leave them about a variable the cases no longer relate to the goal. (sb(β, b) is set at every case child of
a rule on (g, b), clause 1 of 9c, and clause 3 forbids the rule there.)

**The encoding, family by family.** Nothing in 9c's families depended on the case term being a constructor application,
on each hypothesis being `motive f` with f a field, or on one rule per candidate:
- *6.1, 6.2, sb, 6.3 context:* unchanged. Each rule is an induction clause with its re-entry positions; the clauses 1 to 3
  of sb range over all re-entry positions on (g, b′), so several rules per candidate need no new clause. Case hypotheses
  from minors are clauses local to their case position, like induction hypotheses (9c's 6.3: introducer a case child of
  j).
- *6.4 matching, 6.5 decomposition:* an induction clause matches only g; the case term's objects are rigid objects of the
  per-node template G + j (9c). A case term that is a bare field has no rigid object: its template is the field's slot.
- *6.6 links:* the substituted slot zc(β, j) ⇒ L(β, goal, b) = L(t_j at β); for a bare field this is the field's slot,
  which 6.7 sets to code(β, f). The resume links before b and their extra condition after b are 9c's.
- *6.7 eigenvariables:* fields get β's codes under zc(β, j), as 9c's fields; the binders after b get fresh codes. Escape and
  scope are unchanged: every code introduced at β has esc {β}.
- *6.8 groundness and typing:* the fields' type templates come from the minor (after the unification of question 1); an
  induction hypothesis's variables `zs` and a case hypothesis's are compiled from Lean expressions, so their types come
  with them.
- *Refinements:* frame pruning (below(j) holds b, the binders after b, the variables of t_j), exclusive pairs and rank
  width as in 9c.

**Node bounds (6.10.1), extended to the new rules, weak as in 9c.** For each rule e on (g, b): b(e) = max(d(g), 0),
d(j) = b(e) + 1 for each of its positions, cs(e) = 1 + (number of cases), s(g) ≤ cs(e). A case hypothesis or an
induction hypothesis of j has scope term e(h) = d(j), and its premises (the `Qᵢ`, the Prop binders after b) get
d = b(h) + 1, as any clause's. They hold in every model for 9c's reasons: a re-entry child is deeper than its parent, the
introducer of a clause local to j is a case child of j, and a subtree applying e has at least 1 + (number of cases)
nodes. A principle with one minor (`Nat.strongRecOn`) gives cs = 2.

**The decoder's term.** As 9c's, with the principle in place of the eliminator: at α applying e on (g, b), the motive is
the statement as entered, abstracted at b, under α's values before b; p is opened with fresh metavariables, its major
premise unified with b's free variable at α (question 1), the motive assigned, the application checked to have the type
of the target after the binders before b, and applied to α's values after b and the proofs of the Prop binders after b.
Each minor's expected type is `∀ bs, ∀ (after b), target[b := s_j]`; replay of β_j introduces the minor's binders in
order (fields, case hypotheses and induction hypotheses, interleaved as p has them), then the binders after b; b's value at
β is s_j over those free variables (proofs included: `Fin.mk val isLt`); a node using a case hypothesis or an induction
hypothesis with introducer β takes β's free variable at its minor position. `getElimInfo` gives the motive and target
positions of a theorem used as an eliminator as it does for `induction … using`, and it was checked on 4.36.0 on every
principle the shape test accepts above (31 constants). The kernel checks the whole term.

**Exactness for the class.**
- *Every proof of the class gives a model:* 9c's model, with zc for the case children of each rule, the fields' codes,
  b's slot set to s_j, sb with its meaning, u naming β for its case and induction hypotheses, and the bounds.
- *Every model decodes to a proof the kernel accepts:* 9c's argument, read with "a field" for "a constructor field",
  "s_j" for "the constructor's case term" and "a clause local to j" for "an induction hypothesis". It used only that
  t_j is a term over the fields and renv, that every local clause of j is the type of a free variable of the minor at β
  in the frame of question 2, and that the eliminator's application has the motive's type, which the static and the
  decoder's checks establish. Proofs inside t_j are `⋆` in the encoding and the real proofs in the term, which is sound
  by proof irrelevance (as for every proof inside a term since milestone 1).
- A model the decoder rejects is a bug. The four mutation checks of 6.10 test the parts that are new:
  1. an induction hypothesis compiled without its `Qᵢ` premises (it states too much: unsound);
  2. the case hypotheses from proof fields left out (complete proofs lost);
  3. a case hypothesis compiled with the wrong field's eigenvariable (an Env renamed: unsound);
  4. a principle's parameters not unified with the binder's type (its case terms and hypotheses over the wrong
     parameters).

**What does not hold as written, or needed a choice.** Every part of 6.10 holds as written. The choices made, none of
which changes 6.10's specification:
1. `Nat.le_induction` does not exist on 4.36.0: the rejection test uses `Nat.mod.inductionOn` and a test-file principle of
   its shape;
2. "candidate binder" read with 9c's meaning (above);
3. the shape test's details that 6.10 leaves implicit (step 3: the motive's universe set to 0, D a constant applied and not
   a proposition, minors not mentioning the major premise, fields not of function type as in 9c);
4. a rule on b never applies below a case child of a rule on b, even when the case term is a bare field (9c's class).

#### Step 5: the build (commit `590e71b`)

- `CompileOptions.inductionUsing : Array Name` (default empty), `inductionProofFields : Bool` (default false), and the
  testing-only `inductionUsingMutant : String` (`ihPrem`, `dropField`, `wrongField`, `params`). Options
  `solve_by_sat.inductionUsing` (a comma list of names), `solve_by_sat.inductionProofFields`,
  `solve_by_sat.inductionUsingMutant`; in the call `(inductionUsing := [p₁, …])` and `(inductionProofFields := b)`, after
  `(induction := b)`. The docstring and `verbose` (principles rejected with the reason; listed rules left out as covered,
  with the rule that covers them) are updated.
- `shapeTest` (Compile.lean) runs once per listed principle per call; an unknown name is an error, a principle that fails
  is recorded in `Compiled.principlesRejected` and never used. `compileInductions` makes 9c's default rules first, then
  the listed principles of the same type, in list order, with the cover check of question 3 (`Compiled.inductCovered`).
  Case hypotheses from minors and proof fields have origin `.minorHyp j y` and are compiled by `compileLocalToCase` in the
  frame of question 2. The decoder handles `.minorHyp` as `.indHyp` and builds the case term by `tAbs` over the non-IH
  binders.
- `Reference.lean`: 9c's substituted-slot rule made explicit (a marker `sb:<b>` set at a re-entry, erased for the
  binders after b), so that a bare-field case term (`Nat.strongRecOn`) does not let a second rule on b apply below it
  (choice 4).
- With both options at their defaults nothing changes: step 6's off-switch.

#### Step 6: the tests

- **Off-switch** (`Test/m9c2_offswitch.sh`, in `run_all.sh`): 8c-1's 54 encodings byte-identical (`m8c1_offswitch.sh`),
  and `eval_run dimacs9a eval/m9a4/specs_offswitch.jsonl DIR 3 rwtrimcasesind` (9c's setting, `induction` on) gives the
  20 DIMACS files of 9c's code byte for byte: `eval/m9c2/offswitch_md5.txt`, made by 9c's `eval_run` (a worktree at
  `46890bb`). Both PASS.
- **Lean tests** (`Test/M9c2Lean.lean`, in `run_all.sh`; each at its least N with the bounds model check and a
  minimality check at N − 1):
  - strong induction from `∀ n, (∀ m, m < n → P m) → P n` with `Nat.strongRecOn` listed, at 4; no proof without it;
  - a goal that needs the strong hypothesis at a value other than `n - 1` (`m9c2_strong_fun`, at 5);
  - an `inductionOn`-shaped principle on a structure of the test file (`Box.inductionOn`, at 2);
  - `Fin` from a case's `isLt` (at 3; no proof with `inductionProofFields` off), `Subtype` from `property` (at 3),
    `Vector` rewriting with `size_toArray` (at 5, with `rewrite`);
  - the kernel terms of two of them by `#print` (`Nat.strongRecOn n fun n a => …`, `Fin.casesOn i fun val isLt => …`);
  - rejection: `Nat.mod.inductionOn` and the test file's `le_ind`, each "the motive takes 2 arguments, not one" in
    `verbose` (`Nat.le_induction` is absent on 4.36.0, choice 1);
  - the four mutations at the Lean level: `ihPrem` gives a decoder rejection, never a proof; `dropField` loses the `Fin`
    proof; `wrongField` loses a proof on a structure with two data fields and a proof field (`Pair`, proved at 3
    unmutated); `params` loses the proof of a goal with two `Fin` binders of different sizes (`Fin.induction` listed,
    proved at 4 unmutated).
- **Differentials** (`Test/M9c2Diff.lean`, `test_m9c2diff 600 4`, in `run_all.sh`): random forests with three binder tags:
  an `N` type with 9c's default rule and three listed principles (strong: a bare-field case and a hypothesis with its own
  variable and premise `lt`; two-step; pos: a bare-field case with the case hypothesis `pos(f)`), a `Fin`-like type with a
  parameter (case `fmk(rN, f, ⋆)`, case hypothesis `lt(f, rN)`), and a pair with a proof field (case `pmk(f, g, ⋆)`,
  case hypothesis `le(f, g)`). Encoder against `Reference` at N = 1 to 5. The thresholds were written with the test, before
  its first run; after a 100-seed trial only the generator's probabilities were changed (a listed principle seeded with
  probability 3/4, each present with probability 3/4, one data binder more often), so that each kind of proof occurs
  often enough. Result:
  `600 forests, 3000 comparisons, 946 provable; proofs using a rule: Nrec 40, strong 77, two 32, pos 69, Fcases 318,
  PRcases 239; 176 use a listed principle, 65 a principle's case hypothesis, 378 a proof field's, 71 an induction
  hypothesis with a premise; 0 mismatches`; node bounds on models 0 violations.
- **Mutation checks** (forest level, against the reference on the forest as made): `ihPrem` 680 mismatches, `dropField`
  378 (378 proofs lost), `wrongField` 165, `params` 173. All four PASS.
- **The Lean suite** with both options on (`Test/m9c2_lean.sh`, in `run_all.sh`): 9c's script with `induction` on in both
  settings, "on" adding `inductionProofFields` and `inductionUsing = Nat.strongRecOn`, over 9c's files plus
  `Test/M9cLean.lean` and `Test/M9c2Lean.lean`.
  - **Deviation: heartbeats (the owner's decision, 4 December 2026).** At Lean's default `maxHeartbeats` (200000), the
    first run of the script reported FAIL: `Test/M8Probe.lean` had 13 calls in the log off and 12 on. Its output is kept in
    `eval/m9c2/lean_suite_default_hb.log`. Of the 256 calls, those that hit the heartbeat limit:
    - with 9c's setting (`induction` on), 1: M8Probe's `P2` (44:61, at `isDefEq`), *after* its outcome line
      ("proof least 5") was written. The call itself fails at 200000 in 9c's setting too, and 9c's suite passed only
      because the log line came before the timeout;
    - with the 9c-2 options on, 2: `P2` (at `transform`, *before* its line, hence the missing call) and M8C1Lean's `L1`
      (68:74, at `whnf`, after its line "proof least 5", as in the off setting).
    No other call is affected. Their heartbeat use, by bisection on `maxHeartbeats` to 10000 with the suite's options
    (`checkBounds`, `outcomeLog`): `P2` between 290000 and 300000 in 9c's setting, between 470000 and 480000 with the
    9c-2 options; `L1` between 120000 and 130000, and between 300000 and 310000. The extra cost is the listed
    `Nat.strongRecOn`'s rules on every `Nat` binder (2 in `P2`, 4 in `L1`). At 800000 both settings prove `P2` at N = 5.
    The owner's decision: `Test/m9c2_lean.sh` runs both settings with `-DmaxHeartbeats=800000`; no other test and no
    default of the tactic changes. The comparison and its rule (no proof lost, no least N higher) are unchanged.
    The 255 other calls at 200000: 93 proved at the same least N, 0 lower, 0 higher, 2 expected failures that became
    proofs (`M9c2Lean.lean` 137 and 143, the strong-induction goals checked to fail without the principle, now proved
    because the suite lists it), 148 no proof in both, 11 other errors in both, 2 other outcomes changed (two M2
    "not first order" errors whose message names a clause variable with another number).
- **Driver stop rules** (`Test/eval_driver.py`, `m9c2_stop`, exit 17 with `SOLVE_BY_SAT_EVAL_M9C2=<expect.jsonl>`;
  `m9c2-selftest`, in `run_all.sh`): 31 hand-made cases, all pass.
- **The whole of `Test/run_all.sh`** (5 December 2026, tree `590e71b` with the step 6 work; log
  `eval/m9c2/run_all_step6.log`): **exit status 0, 478 minutes**, no FAIL line. The 9c-2 sections: off-switch 54/54 and
  20/20 byte-identical; the differential as above (0 mismatches, four mutations PASS); `Test/M9c2Lean.lean` passes; the
  Lean suite at 800000 heartbeats, 269 calls: 101 proved at the same least N, 0 lower, 0 higher, 2 expected failures
  that became proofs (`M9c2Lean.lean` 137 and 143), 153 no proof in both, 11 other errors in both, 2 other outcomes
  changed (the two M2 clause-variable numbers), PASS; the driver's 9c-2 stop rules 31/31. All earlier sections pass.

#### Step 7: the evaluation's setup (before any run)

- **Inputs** (`python3 Test/m9c2_setup.py specs`, from the committed `eval/m9c2/bench3.jsonl` and 9c's `eval/m9c/`, whose
  input md5 sums it checks first). Group B3: the third benchmark's 24 goals, run kind `bench3` (new in `eval_run`, as 9c's
  `bench2`: `Test/MathBench3.lean`, names resolved in its namespace), each with `using` = the manifest's `U`. Group F2:
  9c's 139 specs, each with `using` = its family 2 obstacles that pass 6.10's shape test, in the population's order.
  The shape test is the tactic's own, run by the new `eval_run shapetest NAMES…` before any run; its verdicts are in
  `eval/m9c2/shapetest_F2.tsv`: **28 of the 54 distinct family 2 obstacles are accepted** (18 of the 28 non-matcher
  eliminators and 10 of the 26 matchers: a matcher whose motive takes one argument passes the test, which step 3's table,
  listing only the 42 non-matchers, did not show), and **103 of the 139 goals** have at least one listed principle.
  Groups B2 and R: 9c's specs unchanged. Expectations: B3 `plain` (only decoder, solver and internal errors stop),
  F2 9c's own (mode `f2`), B2 and R `regr` against the same spec's record in 9c's `B2_rwci` and `R` runs (a stop when
  9c-2 answers "no" at an N where 9c answered "yes").
- **md5 sums**: `shapetest_F2.tsv` 69724dce41e8…, `specs_B3.jsonl` 4e000bbafdcd…, `specs_F2.jsonl` af7b7eb206a3…,
  `specs_B2.jsonl` cb54d950f145…, `specs_R.jsonl` 2002f1dd3d2b…, `expect_B3.jsonl` 7407598b08eb…, `expect_F2.jsonl`
  9fe1ac8475259…, `expect_B2.jsonl` 81ba7d8cebd2…, `expect_R.jsonl` 6125e02733f9….
- **Parts and settings** (`Test/m9c2_run.py`; limits solver 20 s, N loop 120 s, watchdog 300 s, N 1..10, P = 1, cap
  10000 MB; `nodeBounds,exclusivePairs,rewriteTrim` in each): `B3_off` nothing more; `B3_ind` `induction,
  inductionUsing, inductionProofFields`; `B3_rwci` those with `iffEq, rewrite, cases`; `F2` the same as `B3_rwci`;
  `B2` and `R` 9c's setting (`iffEq, rewrite, cases, induction`) with `inductionProofFields` (they list no principle).
  Sizes at N = 5 (countOnly) for R and F2 in `rwtrimcasesind` (9c's) and `rwtrimcasesindpf` (9c-2's, with each
  spec's `using`). Driver stop rules with `SOLVE_BY_SAT_EVAL_M9C2=<expect.jsonl>`, exit 17.

### 9c-2: a stop in step 7, its cause and the fix (M9_PLAN 6.11)

- **The stop.** The first full run of step 7 (started 5 December 2026, 05:09) stopped at 05:40 in group F2, after 30 of
  139 goals (the B3 parts and the pilot's B2 and R records done), on `main:A/Lean.Grind.Field.zpow_add_one`: an
  internal error from `installRule`'s shape check, "the compiled rule `rw.Ne.subst.2@root#5` is [False, Eq …, False,
  Eq …], not the clause [Ne …, Eq …, Ne …] of the selection". Its data, `eval/m9c2/runs/` and `full_driver.log`, is set
  aside and stays in git history up to `b8e0506`; the evaluation is redone from the pilot (6.11, decision 4).
- **The reproduction** (this goal alone, five option sets): F2's setting, internal error; F2's setting with no listed
  principle, internal error; 9c's setting with `inductionProofFields`, internal error; 9c's setting with
  `inductionUsing`, a timeout at N = 4; 9c's setting, a timeout at N = 4 (as in 9c's own run).
- **The cause.** With `inductionProofFields`, the instance binder `inst : Lean.Grind.Field α` passed the candidate test
  (9c had rejected it: `Field.mk`'s fields include proofs). Its case hypotheses, among them `mul_inv_cancel : ∀ {a},
  a ≠ 0 → a * a⁻¹ = 1` and `zero_ne_one : 0 ≠ 1`, were compiled from the constructor's type by `compileLocalToCase`
  **without SPEC 4.1's preprocessing**, so `Ne` stayed folded. The premise `a ≠ 0` became a target atom with head
  `Ne`, the rewrite selection made a substitution rule for it, and `installRule` preprocesses a rule's statement before
  compiling it (unfolding `Ne` to `→ False`), so the compiled rule did not match the selection's clause. A listed
  principle's case hypotheses (its minor premises' propositions without the motive) took the same path, and so did a
  listed principle's induction hypotheses, whose premises `Qᵢ` come from the principle's type. The forest-level
  differential cannot see it: it never goes through Lean's preprocessing. The decoder was already right: it states a
  local hypothesis as `preprocess (inferType h)` (`Decode.lean`, the statement as compiled).
- **A second bug, in the harness.** `eval_driver.py`'s `STOP_NAME` had no entry for 17 (nor for 14 and 16), so printing
  the stop raised `KeyError: 17` and the driver exited 1 instead of 17. The stop itself fired, and the run script
  stopped.
- **The fix** (decision 1). In `compileInductions`, a case hypothesis (origin `.minorHyp`: proof fields and listed
  principles' premises) is preprocessed before it is split and compiled, and so is a listed principle's induction
  hypothesis. Why nothing else needs the change: 9c's induction hypotheses are `motive f` with the motive
  `fun b => ∀ (binders after b), body`, and `body` is the goal position's target, compiled from the preprocessed
  statement; `instantiateMVars` β-reduces the application, so the hypothesis is that preprocessed statement with a
  field (a free variable) for the binder, and preprocessing changes nothing. 9b's case hypotheses (`compileCases`) are
  the disjuncts, the witness's body or nothing, all parts of an elimination clause's head, which is itself compiled from
  a preprocessed statement. So with `inductionProofFields` off and no principle listed, nothing changes (the
  off-switch below).
- **Instances** (decision 2). `inductCandidate` with `proofFields`: when the binder's type is a class (`isClass?`), a
  propositional field is rejected as in 9c, with the reason "… is a proof, and T is a class: an instance gets no case
  analysis on its proof fields (M9_PLAN 6.11)", which `verbose` shows. An instance of a class with only data fields
  (such as `Inhabited`) stays a candidate, as in 9c.
- **The instance count** (for the defaults decision at the end of milestone 9). In 9c every candidate binder got exactly
  one rule, so 9c's records' `induct_rules` count the candidate binders; their types are classes when Lean's
  `isClass` says so (checked for every type that occurs: `Inhabited`, `Monad` and `Std.PRange.Least?` are classes).
  Group R: 770 candidate binders in 326 of 400 records, **20 instances** (19 `Inhabited`, 1 `Monad`), in 20 goals,
  used in 0 proofs. Group F2: 226 candidate binders in 123 of 139 records, **9 instances** (5 `Inhabited`, 4
  `Std.PRange.Least?`), in 9 goals, used in 0 proofs.
- **The harness fix** (decision 3). `STOP_NAME` names 14, 16 and 17; the line is printed by `stop_line`, and
  `m9c2-selftest` prints a stop of each code of `STOP_CODES` (10 to 17): 38 passed, 0 failed (31 rules, 7 codes).
- **Tests** (`Test/M9c2Fix.lean`, in `run_all.sh`; exit 0):
  - `fix_field`: `Recip` with the proof field `cancel : val ≠ 0 → val * inv = 1`; proved at N = 10 with `rewrite`,
    `induction` and `inductionProofFields` (kernel-checked, bounds model check), the proof rewriting with the case
    hypothesis's equation (`Eq.mpr (congrArg (fun y => Q y) h) …` applied to `cancel …`); no proof at 9, nor at 10
    without `rewrite` or without `inductionProofFields`.
  - `fix_listed`: `recip_ind`, whose minor premise has `n + 1 ≠ 0 → n + 1 - 1 = n`; proved at N = 8 with `rewrite` and
    `inductionUsing := [recip_ind]`, rewriting `B (n + 1 - 1) n` to `B n n` with that equation; no proof at 7, nor at 8
    without `rewrite` or without the principle.
  - The mutation check `noPreprocess` (testing option `solve_by_sat.inductionUsingMutant`, new value): `fix_field`'s
    goal raises the stop's internal error (`rw.Ne.subst.2@ground#3 … not the clause [Ne …] of the selection`), and
    `fix_listed`'s loses its proof at 8 (its `≠` premise is a target too, but without a substitution rule for it: the
    proof is lost because `hne`'s `m + 1 = 0 → False` no longer matches `n + 1 ≠ 0`).
  - An instance of `Pointed` (a class with the proof field `pt_eq`) gets no rule with `inductionProofFields`, and
    `verbose` gives the reason above.
- **The checks before the pilot** (6.11, decision 5; `Test/m9c2_fixchecks.sh`, log `eval/m9c2/fix_checks.log`, tree
  `b2d735d`, 69 min): **exit status 0**. Full build of every test target (113 jobs); the off-switch 54 of 54 and 20 of 20
  byte-identical; `Test/M9c2Lean.lean` and `Test/M9c2Fix.lean` pass; the differential as before (3000 comparisons, 946
  provable, 0 mismatches, four mutations PASS); the Lean suite at 800000 heartbeats exactly as in step 6 (269 calls: 101
  at the same least N, 0 lower, 0 higher, 2 gained, 153 no proof in both, 11 other errors in both, 2 M2 messages
  changed), PASS; the driver's 9c-2 stop rules 38 of 38. The full `run_all` runs at the end.
- **The first evaluation set aside**: its last driver log committed (`f248556`), then `eval/m9c2/runs/`, `pilot/`, the
  driver logs and `STATUS.md` removed (`c1833f4`); its runs stay at `b8e0506`. `eval/m9c2/report.py` reads both from git
  history for EVAL9C2.md's section on the first evaluation (part of its data guard). The specs, expectations, settings
  and limits are unchanged (their md5 sums as in step 7's setup).

#### Step 7 again, and step 8: the evaluation after the fix (`eval/m9c2/EVAL9C2.md`)

- **Pilot** (5 runs per part, 09:03): no stop; projection 4.7 h for the runs (F2 2.3 h, R 2.4 h), under 6.10's 48 h, so
  the full run started detached at 09:11 (`Test/m9c2_full.sh`). Runs, sizes and the final `check` ended by 19:30 with
  **1729 records and 0 stops** (`a922da7`).
- **Outcomes.** B3: every option off 0 of 24; `induction` with the 9c-2 options 22; with `iffEq`, `rewrite`, `cases` too,
  **24 of 24**. Each B3 proof at its hand count, except `strong_cases` (hand count 8, found at 7 with `cases`); the two
  missing in `B3_ind` are `strong_cases` and `vector_rewrite`, labelled as needing `cases` and `rewrite`. Listed
  principles in the proofs: `Nat.strongRecOn` (7), `Nat.caseStrongRecOn` (1), `Fin.induction` (1); all 8 listed
  principles of B3 pass the shape test. F2: **0 of 139 proved** (100 timeouts, 32 no proof up to 10, 7 oom); 104
  listed rules left out as covered by a rule already made (6.10's cover check). B2: 37 of 40, each at 9c's N.
  R: 190 of 400, all at 9c's N; one lost, `main:B/Std.ExtDTreeMap.Const.size_insertMany_list_le/5`, proved at
  N = 3 in 9c and now a timeout at N = 3 (a resource limit at the same N, not an UNSAT, so not a stop).
- **Sizes at N = 5** (countOnly, 9c's setting against 9c-2's): R ×1.012 in all (322 of 400 specs unchanged; per spec at
  most ×2.70); F2 ×1.017 (112 of 139 unchanged). The F2 maximum, ×80546, is
  `String.Slice.Pattern.Model.IsRevMatch.exists_isLongestRevMatch`: in 9c's setting the root's size bound exceeds 5,
  so its CNF is the early exit's single clause; with `inductionProofFields`, `String.Slice` and `String.Slice.Pos`
  become candidates, and their case rules make the root reachable (80,546 clauses).
- **The report** (`python3 eval/m9c2/report.py`): written three times, byte-identical (md5 `addf574c38a9…`), twice under
  `PYTHONHASHSEED` 1 and 987. Its first section records the first evaluation, its stop and where its data is.

#### Step 9: the end record

- `Test/m9c2_end.sh` → `eval/m9c2/run_all_end.log`: **`run_all` exit status 0**, started 2026-12-05 19:31, ended
  2026-12-06 03:47, 496 min, tree `b72dce1` (clean). Every section passes, the 9c-2 ones included: off-switch 54/54 and
  20/20, the differential (0 mismatches, four mutations), `M9c2Lean`, `M9c2Fix`, the Lean suite at 800000 heartbeats
  (269 calls, PASS), the driver's 9c-2 stop rules 38/38.

Regression: `Test/run_all.sh` (milestones 0 to 9c-2) exit status 0 on 6 December 2026, 496 min, tree `b72dce1`
(`eval/m9c2/run_all_end.log`).

### The test machine's memory upgrade (6 December 2026)

- The owner upgraded the memory of the 9b-m machine: `MemTotal` 32,803,980 kB (31.3 GiB; `free -h` 31Gi), about
  1.8 GiB in use before any run; swap unchanged (2 GiB partition). Kernel 7.3.6-arch1-2. The cgroup still delegates
  `cpu memory pids`, and `vm.overcommit_memory` is still 1.
- **Owner's decision.** The machine's ceiling for the cap is now **24 GB**, leaving about 7 GiB for the system, Firefox and
  Claude Code (it was 10 GB, with 15 GiB). The ceiling is not the cap: **9b-2 stays at 10 GB** as pre-registered (6.7,
  decision 2; 6.12), so its comparisons with 9a-5's `strict_B` and `strict_R` (10 GB) stay at the same cap (decision 3).
  The cap for later stages (milestone 10's final evaluation) will be set by an amendment. `MemorySwapMax=0` and one run
  at a time are unchanged.

### 9b-2: case splits on a proposition and proof by contradiction (M9_PLAN 6.12; 6 December 2026)

**Start.** `m9` at `3bbb472`, clean. The memory upgrade and the owner's decision on the cap are recorded above (commit
`87ff8ee`). M9_PLAN.md with the two edits of the 9b-2 prompt has md5 `72d803fc5b774b15bbd3739842a1a663`, as required,
and M9_DESIGN.md is unchanged (`6c59a2447dc8b4fe1ab45ef862dcec8d`) (commit `daf7870`).

#### Step 2: the benchmark, committed before any 9b-2 code

`Test/MathBench4.lean`, 24 theorems in namespace `MathBench4`, 8 per area:
- **proof by contradiction** (`contra_*`): `¬¬A → A`, contraposition, Peirce's law (two nested contradictions),
  `¬∀ → ∃¬`, `¬∃¬ → ∀`, and three order facts on `Nat` from `Nat.lt_of_not_le`, `Nat.le_trans` and `Nat.lt_irrefl`;
- **case splits on a proposition** (`split_*`): in logic (3), orders (`x ≤ y`, 2), equalities (`a = b`, 2), and one
  whose proposition is not a candidate (`P n`, which occurs only as `P ?n`);
- **combined** (`mixed_*`): with `cases` (`Or.elim` twice, `Exists.elim`, an `Or.elim` of `Nat.lt_or_ge`), `rewrite`
  (one each) and `induction` (one each).

**Deviation: no `by_contra`.** Core Lean 4.36.0 has no `by_contra` tactic (it is Batteries' and Mathlib's: `by_contra hn`
gives "unknown tactic"). The proofs use `apply Classical.byContradiction; intro hn`, or `Classical.byContradiction (fun hn
=> …)` inside a term, which is the term `by_contra` builds. `by_cases` is in core and is used. Each proof uses only
`intro`, `exact`, `cases`, `induction`, `rw`, `by_cases` and `Classical.byContradiction`, with no `simp`, `omega` or
`decide`; it compiles on 4.36.0 with no warning.

Above each theorem a comment gives H, the label, the hand count with its breakdown, and for a case split the
proposition and its candidate status with the reason. The count is as in 9c's benchmark, every node 1. An elimination
clause of 9b counts 1 with its source clause: 9c-2's `strong_cases` was counted 8 with `Or.elim` and `hz` as two nodes,
and its proof was at 7. Labels: `byContra` 8, `byCases` 8, `byContra+cases` 2, `byCases+cases` 2, and one each of
`byContra+rewrite`, `byCases+rewrite`, `byContra+induction`, `byCases+induction`. Hand counts from 4 to 10. Of the 12
case splits, 11 split on a candidate and 1 (`split_not_candidate`) does not.

`Test/m9b2_bench_manifest.py` (9c-2's script, adapted) writes `eval/m9b2/bench4.jsonl` (key `bench4:<name>`, `thm`,
area, statement as written, H, label, count, breakdown, `split`, `candidate`, `candidate_reason`). It checks mechanically:
- H is exactly the qualified constants the proof names, less `Classical.byContradiction`, `Or.inl`, `Or.inr`, `Or.elim`
  and `False.elim`;
- the label has `byContra`, `byCases` or `induction` exactly when the proof uses `Classical.byContradiction`,
  `by_cases` or `induction`;
- a split line exists exactly when the proof uses `by_cases`, and its proposition is the one after `by_cases h :`;
- every count is the sum of its breakdown's top-level terms, and at most 10.

md5 (commit `3fda620`, the two files on their own):
- `Test/MathBench4.lean` `7bcf05fa4c547d9012bde4402b9c5e1c`
- `eval/m9b2/bench4.jsonl` `6ffe73653ae8965127de42e0ae8de592`

`Test.MathBench4` is added to the `EvalLib` roots of `lakefile.toml` and to `run_all.sh`'s build line, with the manifest
script (commit `6609a7c`). `solve_by_sat` has not been run on them.

#### Step 3: names and axioms, checked on 4.36.0

- `Classical.em : ∀ (p : Prop), p ∨ ¬p` (p explicit).
- `@Classical.byContradiction : ∀ {p : Prop}, (¬p → False) → p` (p implicit).
- `@Classical.byCases : ∀ {p q : Prop}, (p → q) → (¬p → q) → q` (not used: a split is `Or.elim` of `Classical.em`).
- `@Or.elim : ∀ {a b c : Prop}, a ∨ b → (a → c) → (b → c) → c`.
- `@absurd : {a : Prop} → {b : Sort u_1} → a → ¬a → b` (not used by the encoding: `False.elim` and the clause of `¬A`
  do its work, M9_DESIGN 4.1).
- Lemmas of the benchmark: `Nat.lt_of_not_le : ¬a ≤ b → b < a`, `Nat.le_trans`, `Nat.lt_irrefl : ¬n < n`,
  `Nat.lt_or_ge : n < m ∨ n ≥ m`, `Nat.lt_or_lt_of_ne : a ≠ b → a < b ∨ b < a` (all as written). `≥`, `>`, `≠` and `¬`
  are unfolded by the compiler (`Compile.lean`, `unfoldedConsts`).
- **Axioms.** `Lean.collectAxioms : {m : Type → Type} → [Monad m] → [MonadEnv m] → Name → m (Array Name)` (in `Lean`,
  `Lean.Util.CollectAxioms`) takes the name of a declaration in the environment and returns the axioms its value and
  type depend on, transitively. A proof term is checked by adding it as a theorem first (as `#print axioms` does). On
  4.36.0: `Classical.em` and `Classical.byContradiction` give `#[propext, Classical.choice, Quot.sound]`; a theorem
  proved with `Classical.byContradiction` gives the same; `⟨h.2, h.1⟩ : B ∧ A` gives `#[]`. So the test of 6.12 is
  `Classical.choice ∈ collectAxioms n`.

#### The argument (6.12), written before any 9b-2 code

**Two parts of 6.12 did not hold as written. Claude Code stopped here (step 4)** and reported them with the fixes it
proposed (below, "Parts of 6.12 that do not hold as written"). The owner accepted both fixes, the argument's answers
(the substituted-slot literal carried along the resume edge included) and the `by_contra` deviation (M9_PLAN amendment
6.13, 6 December 2026). The argument assumes both fixes.

**Forest objects.** 9b-2 adds, only when its options are on:
- *byCases.* For each candidate p (below), the **excluded-middle clause** E_p: head `p ∨ ¬p`, no variables, no premises,
  proof `Classical.em p`, origin `.em`. It is placed in its scope (below). Its **elimination clause** e_p is made by 9b's
  `Or.elim` machinery, with 9b's fix 1: its two case positions get fresh copies of e_p's frame (root eigenvariables by
  name). Their case hypotheses are p′ and ¬p′ (a clause with head `False` and one premise position, target p′), with p′
  the template under the copies. e_p is local where E_p is. With `cases` off, only the E_p get elimination clauses, and no
  `False.elim` is made.
- *byContra.* For each proposition position g (not a data position) whose target is not `False`:
  - the **contradiction rule** k_g, a built-in clause local to g, with head tgt(g), no variables, and one premise F_g. Its
    proof is `Classical.byContradiction`;
  - F_g is a goal position with target `False`, no eigenvariables, one Prop binder `¬tgt(g)`, and env the goal frame of
    g, `Env(g) ∪ eig(g)`;
  - the hypothesis h_g is the clause of that binder, local to F_g. It has head `False`, no variables, env the goal frame
    of g, and **one premise whose position is g itself** (the resume premise).

  F_g's target is `False`, so it gets no rule of its own. The only new edge into an existing position is h_g's premise,
  so the forest stays finite.
- *Order.* The candidates are read from the forest before any 9b-2 object is added. The case hypotheses of the e_p and
  the targets of their premise positions are not sources, or a split would make new candidates without end. Then the
  E_p and e_p are added, and then k_g, F_g and h_g for every proposition position, including the premise positions of
  the ¬p′ hypotheses.

**Candidates (byCases).**
- The templates are:
  - the target of every proposition position;
  - the head of every clause that is not an elimination clause, a generated rule or a 9b-2 object: H, local
    hypotheses (with their split paths and `propext` paths), and the case hypotheses of 9b and 9c.

  Following SPEC 4.2 ("opaque atoms"), every target and head is an atom template in its own right, connectives included.
  Premises are covered as the targets of their positions.
- A template is kept if it has no clause variable and no level variable (a level variable is a variable of its clause,
  SPEC 4.3), and is not `True` or `False`.
- A **copy** v′ in a case position, its `∃` eigenvariable and a 9c field are variables of that case position. Within a
  case child each has one value, as an eigenvariable has, so they are not clause variables.
- Templates are deduplicated by equality of `Term`. Templates are first order over static names, with levels normalized
  (`Level.normalize`, already done by the compiler), so equality is α-equivalence.

**Scope of E_p (question 3).** E_p is placed in the innermost scope whose own variables p uses:
- **global** if p is ground;
- **local to the root** if p uses only root eigenvariables;
- **local to the goal position g** whose own eigenvariables it uses;
- **local to the case position j** whose own variables it uses (copies, the `∃` eigenvariable, fields). This is fix A,
  below.

The innermost scope is well defined. Each template comes from one place in the forest, whose frame is a chain of nested
scopes (env(g) contains the frame of every scope around g), and a deduplicated template has the same variables wherever
it came from. Root eigenvariables are never copied (9b fix 1), so a case position's own variables are never root ones.

*Which instances a node may use.* An instance of E_p local to g is p under the values of an introducer γ on the node's
path:
- **γ entered g:** p under γ's fresh eigenvariables;
- **γ re-entered g (9c) at a binder b at or before the last of g's binders that p uses:** p under γ's values, with b
  substituted or later binders fresh.

A re-entry at a binder after p's last binder keeps every value p uses, so its instance is that of a node above it on
the path. Leaving those re-entries out is only a symmetric duplicate. In the encoding this is 9c's u rule with
hypPos(E_p) = 1 + the index, among g's own binders, of the last one p uses: u may name a node with ¬rs, or a re-entry
child of a binder with index < hypPos. Every such instance is a closed proof, `Classical.em` of a proposition whose free
variables are in scope at the node, so any one of them is a real proof. For a case position, γ is the case child (9b's
rule u ∧ cl ⇒ zc(γ, j)) and p′ is under γ's copies. For a global E_p there is one instance.

**The proof class (SPEC 2.2, extended over 9b, 9c and 9c-2).** A node solves an instance of a proposition position g:
the target under the values of g's frame, with a context of hypotheses and eigenvariables. Besides the steps of 9b and
9c:
- **Contradiction.** A node α solving an instance I of g, with target T, may apply k_g. Its one child β proves `False`,
  with α's context plus the hypothesis h : ¬T. Any node δ in β's subtree whose target is `False` may apply h. It may use
  the h of any such β on its path; there are several when contradictions nest. δ's one child π **resumes g at α′**, the
  parent of the β that introduced the h used. π solves I(α′) with π's own context (everything introduced on its path),
  and introduces no binder of g. In Lean, `Classical.byContradiction (fun h => body(β))`, and h applied as
  `h body(π)`.
- **Case split.** A node α at any proposition position may apply e_p for an instance p₀ available at α (above). Its two
  case children resume α's instance, as in 9b, with the hypotheses p₀ and ¬p₀. In Lean,
  `Or.elim (Classical.em p₀) (fun hp => body₁) (fun hn => body₂)`, with motive the target. E_p may also be applied as an
  ordinary clause to a target `p₀ ∨ ¬p₀`.
- The size is the number of nodes: k_g's node 1, β 1, δ 1, π 1. e_p is 1 node with no premise, and each case child 1.

**Question 1: how π resumes g at α, and how it fits 9b's r.** It does not use r.
- r(α, β) means "β is a case child of α" and forces gp(β, g) for α's g (the resume clause). β of k_g solves F_g, not g,
  so it has no r. π's parent is δ, not α.
- π gets gp(π, g) from the ordinary premise clause cl(δ, h_g) ∧ y(δ, π, 0) ⇒ gp(π, g), because h_g's premise position is
  g.
- π's slots come from the ordinary parent link of h_g's premise, over every variable of g's goal frame. h_g's frame is
  env(F_g), which is g's goal frame with the same names, so no copy is needed. **eig(g) is always linked**, whatever
  frame pruning says, as 9b's resume links are; frame pruning gets below(F_g) ⊇ goalFrame(g) and below(h_g) ⊇
  goalFrame(g), and the cycle g → k_g → F_g → h_g → g is cut there.
- The chain that makes π's instance α's, each link an equality under literals the model makes true:
  1. L(π, goal, v) = L(δ, clause, v): the parent link, under cl(δ, h_g) and y(δ, π, 0);
  2. L(δ, clause, v) = L(β, goal, v): the introducer link, under u(δ, β) and cl(δ, h_g);
  3. L(β, goal, v) = L(α, clause, v): k_g's parent link, under cl(α, k_g) and y(α, β, 0);
  4. L(α, clause, v) = L(α, goal, v): the introducer link of a built-in rule, u(α, α).
- **A new literal rp(π)**, "π is the premise child of a ¬tgt hypothesis", with its definition in both directions:
  - cl(δ, h) ∧ y(δ, π, 0) ⇒ rp(π), for each h_g;
  - rp(π) ⇒ ∨_δ y(δ, π, 0);
  - rp(π) ∧ y(δ, π, 0) ⇒ ∨_h cl(δ, h);
  - rp(π) ⇒ rs(π);
  - rs(π) ⇒ ∨_α r(α, π) ∨ rp(π). This replaces 9b's rs(π) ⇒ ∨_α r(α, π) when byContra is on.

  So π counts as resuming for 9b's two uses of rs: it gets no eigenvariable codes (the constraint is conditioned on
  ¬rs), and u never names it for a non-built-in local clause of g. It has no r, so 9b's resume gp clause and resume links
  do not apply to it. With byContra on and `cases` off, rs is allocated, which before was only when the forest has case
  positions, and the ¬rs conditions of 6.3 and 6.7 are emitted.
- **9c's sb through the new edge.** For each induction candidate (g, b):
  - cl(α, k_g) ∧ y(α, β, 0) ∧ sb(α, g, b) ⇒ sb(β, g, b);
  - cl(δ, h_g) ∧ u(δ, β) ∧ y(δ, π, 0) ∧ sb(β, g, b) ⇒ sb(π, g, b).

  9c's argument, "a slot that holds a substituted term has sb true", is by induction along the path. It extends to the
  new step: π's slot b is α's (the chain), and sb(α) ⇒ sb(β) ⇒ sb(π), so clause 3 still keeps a rule off a substituted
  slot. In the model from a proof, sb(β, g, b) has the meaning "α's slot b is substituted", so the clauses hold. sb at β
  is read by no other clause, since β is not in g.

  6.12 does not mention this. Without it π could apply induction on a substituted slot, which is not a proof of the
  class. This is part of the argument, accepted in 6.13, which adds a mutation check that drops it and a test where it
  matters (an induction inside a contradiction).

**Question 2: which introducer u may name for local clauses of g used inside the case child.** Inside β's subtree, π's
included:
- **A non-built-in local clause of g** (its hypotheses, and the E_p local to g): 9b's and 9c's rule, unchanged. u names a
  node solving g that entered it, or a re-entry child before the clause's binder, and it must be an ancestor of δ. Such a
  node is α or above it, or a node in π's subtree that solves g again (a re-entry below π). It is never β, which solves
  F_g (u ∧ cl ⇒ gp(γ, g) fails), and never π (rs). Its free variable is in scope at δ in the Lean term, since the lambda
  of `byContradiction` is inside it.
- **A built-in rule of g, k_g included:** only at its own node, which solves g (u(δ, δ); 9b fix 2). π may apply them: an
  introduction rule of T, or k_g again.
- **h_g:** a local clause of F_g; u names a node that entered F_g, a β on δ's path. Each is a real hypothesis in scope,
  and its premise resumes the instance of its own β's parent.
- **Clauses introduced between β and π** (the `A` of `[A ⊢ False]` in `¬¬A → A`): ordinary locality. Their introducer is
  an ancestor of π, so π's subtree may use them. In Lean, π is inside their lambdas.

**The encoding, family by family.** The model from a proof: number the nodes breadth first; give each node its cl and
gp (gp = g for π and for a case child); set y, r, rs, rp, zc and sb to their meanings; set u as in the two questions;
label every object and slot by its value.
- **6.1 node assignment.** Unchanged. rp is in no at-most-one group.
- **6.2 tree shape.** k_g's premise and h_g's premise are ordinary premises (the latter's position is g). rp's definition
  is a new family, "15 contradiction (resume through ¬tgt)". e_p's cases are 9b's.
- **6.3 context.** E_p local to g: the u rule with its hypPos. Local to j: 9b's case rule. Global: unchanged. h_g: an
  ordinary local clause of F_g, introduced by the node that entered F_g. The ¬rs conditions now apply when the forest has
  case positions *or* contradiction rules.
- **6.4 matching.** k_g: its head is tgt(g) over its own clause slots, which the introducer link equates with α's goal
  slots, so it always matches. Built-in, it matches only g. h_g: head `False`, no arguments. E_p: as any clause. e_p:
  none (elimination).
- **6.5 decomposition.** New rigid objects: the arguments of k_g's and E_p's heads. Nothing else changes.
- **6.6 links.** As above (the chain; eig(g) always linked). e_p's case links are 9b's (fix 1).
- **6.7 eigenvariables, scope and escape.** π gets no code: its slots are α's, with esc ⊆ α's ancestors and α. 9b's
  induction on node order extends: a ¬tgt premise child's slots are δ's clause slots, which are β's goal slots, which are
  α's. Scope and escape are unchanged.
- **6.8 groundness and typing.** π's eigenvariable slots stay candidates (activation gp). Their labels are α's, terms in
  scope at π. E_p, e_p, k_g and h_g have no clause variables.
- **6.10 refinements.** Symmetry breaking keeps every edge under a breadth-first renumbering. Pair pruning, candidate
  pruning and the ladder are unchanged. Frame pruning: as above. Exclusive pairs: no new group.

**Node bounds (6.10.1), extended soundly.**
- **k_g:** k_g ▷ g only. b(k_g) = d(g), d(F_g) = 1 + d(g), cs(k_g) = 1 + s(F_g).
- **h_g:** h_g ▷ every position with target `False`. e(h_g) = d(F_g), and cs(h_g) = 1 + s(g). Its premise edge to g
  gives d(g) ≤ 1 + b(h_g) as a minimum. That never lowers d(g), since b(h_g) ≥ e(h_g) = d(g) + 1.
- **E_p:** cs = 1, and e = d(g) (local to g), dz(j) (local to j) or 0 (global). **e_p:** 9b's weak bound, cs = 1 + 2.
- **The cycle** g → k_g → F_g → h_g → g. Both fixpoints of `NodeBounds.compute` relax from infinity, so they handle it:
  - d is a shortest-path fixpoint;
  - s is the least size of a finite derivation, a lower bound on every subtree that solves the position, since π's
    subtree applies some c′ ▷ g.

  So the bound through h_g is not weak, and no code change is needed there.
- **Why they hold in every model:**
  - β is at depth ≥ depth(α) + 1 ≥ d(F_g), and so is every introducer of h_g;
  - π is at depth ≥ depth(δ) + 1 ≥ b(h_g) + 1, and solves g;
  - a subtree applying h_g has 1 + (π's subtree) ≥ 1 + s(g) nodes;
  - the early exit is unchanged.
- **The check on models:** `checkBounds` on every decoded proof, in the tests and the differentials.

**The decoder.**
- **k_g at α:** `@Classical.byContradiction T (fun h : ¬T => body(β))`, with T the current target. β introduces the
  binder of F_g, then replays its clause on `False`.
- **δ applying h_g:** the local clause of β's fvar, `h body(π)`.
- **π:** replayed as a node of g with the binder values of α (the parent of h's introducer), with no intros, on target
  T.
- **E_p:** `Classical.em p₀`, with p₀ the template under the introducer's values: the binder values the decoder keeps
  per node of g (9c), or a case child's copies.
- **e_p:** 9b's `Or.elim` with that proof as its major premise.
- The kernel checks the term. A goal-local clause whose introducer resumes is rejected, as in 9b.

**Exactness for the class.**
- *Every proof of the class gives a model:* the model above. Each new clause states a fact of the proof: rp's meaning,
  π's slots equal to α's, sb's meaning, u naming a real introducer the rules allow, E_p's instance from its introducer,
  and the bounds.
- *Every model decodes to a proof the kernel accepts:*
  - 6.1, 6.2 and rp give a tree in which every node with rp is the premise child of an application of some h_g, and every
    node with rs and no rp is a 9b or 9c case child;
  - by the chain, π's instance of g is the type of the premise of the hypothesis its parent applies;
  - u names an introducer in scope (F_g's entering node, or g's entering or re-entry node, or a case child);
  - escape keeps every fresh eigenvariable in its lambda;
  - sb keeps induction off substituted slots;
  - matching, decomposition and groundness are as before.

**Size.**
- **byContra:** G grows by one position per proposition position (F_g), and C by two (k_g, h_g). The new matching is
  mostly h_g against `False` targets. rp adds N variables and O(N²·C_h) clauses. The chain's links are ordinary links
  over g's goal frame. sb adds O(N³) clauses per induction candidate.
- **byCases:** two clauses and two case positions per candidate. Their matching, links and case links are 9b's.

The sizes of step 7 measure this per family.

**Parts of 6.12 that do not hold as written, and the fixes (accepted in 6.13).**

- **A. The scope of a candidate taken from a case hypothesis.** 6.12 names the case hypotheses of 9b and 9c as sources,
  and places E_p in three ways: global, local to the root, or local to "the goal position whose eigenvariables it uses".
  A case hypothesis is compiled over its case position's variables:
  - the fresh copies of 9b's fix 1, for every non-root frame variable;
  - `Exists.elim`'s eigenvariable;
  - 9c's fields.

  So its template, such as `P x` from `∃ x, P x`, or `x ≤ c′` with c′ a copy, is usually neither ground nor over root
  eigenvariables only, and those variables belong to no goal position. None of the three placements applies.

  **Proposed fix:** a fourth placement. Such an E_p is local to that case position j, as its case hypotheses are,
  introduced by the case child (9b's rule u ∧ cl ⇒ zc(γ, j)). Its instance is under that child's copies; the elimination
  clause is local to j too (9b: "one made from a case hypothesis is local to j like it"). This loses nothing and adds no
  new mechanism. The alternative is to leave such templates out, which would drop every split on a hypothesis obtained by
  destructuring.
- **B. The contradiction rule's child is not a 9b case child.** 6.12 calls the rule "an elimination rule with one case
  child" whose hypothesis is "local to (rule, case child), as 9b's case hypotheses are". In 9b a case child resumes its
  parent's goal position (r ∧ gp(α, g) ⇒ gp(β, g)), but this child solves `False`, not tgt(g). So it cannot be a 9b case
  child.

  **Proposed fix:** encode the rule as the built-in clause k_g above. It has head tgt(g) and one premise position F_g,
  with target `False` and the one Prop binder `¬tgt(g)`. Its child enters F_g, and the hypothesis is the local clause of
  that binder. The proofs, node counts, Lean term and locality are those of 6.12: F_g is entered only by the children
  of k_g, so "local to F_g" is "local to (rule, case child)". Only the resume premise of h_g is new (question 1).

Everything else in 6.12 holds as written, with the choices stated above:
- byContra on proposition positions only;
- connective targets and heads as opaque atoms;
- copies counted as case variables;
- candidates read before 9b-2's own objects;
- sb carried through the new edge;
- the bounds unchanged in code.

#### Step 5: the build

- **Options.** `CompileOptions.byCases` and `byContra` (default false), and the testing-only `emMutant`. Options
  `solve_by_sat.byCases`, `solve_by_sat.byContra` and the testing-only `solve_by_sat.byContraMutant` (`em`, `link`,
  `scope`, `sb`); in the call `(byCases := b)` and `(byContra := b)`, last, in that order. The docstrings of both options
  and of the tactic say that **both make proofs classical** (a proof that uses either depends on `Classical.choice`).
  `verbose` lists the excluded-middle clauses with their scopes, the candidates left out with the reason, and the number
  of contradiction rules.
- **Forest** (`Forest.lean`). Two clause fields: `contra : Option Nat` (k_g, the contradiction rule of goal position g)
  and `resumes : Bool` (h_g, the hypothesis `¬tgt(g)`, whose one premise is g itself). The pure constructors, shared by
  the compiler and the differentials:
  - `emCandidates`: the targets of the proposition positions and the heads of the clauses that are not elimination,
    data or built-in clauses, deduplicated by equality in first-occurrence order. `True`, `False` and any template with a
    variable that no scope owns (a clause or level variable) are left out. The scope is the innermost one whose own
    variables the template uses (`emOwners`: a goal position owns its eigenvariables; a case position its copies, its
    `∃` eigenvariable and its fields): global if ground, a goal position, or a case position (fix A).
  - `emHypPos`: for a clause local to goal position g, one more than the index of the last of g's binders it uses (9c's
    hypothesis position, so that a re-entry at an earlier binder keeps it and one at a later binder introduces it
    again).
  - `addEm` (test forests only): `p ∨ ¬p` with its `Or.elim` and two case positions (case 1 the hypothesis `p′`, case
    2 the clause `False ← p′`), with 9b's copies.
  - `addContra`: for each proposition position g whose target is not `False`, k_g (built-in, local to g, head tgt(g),
    premise F_g), F_g (target `False`, env the goal frame of g, one hypothesis) and h_g (local to F_g, head `False`,
    premise g, `resumes`).
  - `varsBelowAll`: the resume premise is not a child of h_g in the first pass (it is an ancestor); `resumeFix` then
    computes the least fixpoint with h_g reading what a resuming node of g reads (below(g), eig(g) and what g's re-entry
    positions read). Without contradiction rules the result is the old one, unchanged.
- **Compiler** (`Compile.lean`). With `byCases`, the expression of each target and head template is recorded at its
  first occurrence, with its local context and the kinds of its free variables (`recordAtom`). After the forest is
  built (9b's cases included), and before 9c's `hypPos`, the rules and trimming, `addEmClauses` compiles `p ∨ ¬p`
  (preprocessed: `Or p (p → False)`) for each candidate in its recorded context, with origin `.em k`, through
  `compileClauseAlong`, which makes its `Or.elim` clause and case positions whether or not `cases` is on. It checks that
  the first case hypothesis is the candidate under the case's copies. A candidate whose expression mentions a hypothesis
  (a proof inside a term) is left out with the reason. So the candidates are read before 9b-2's own objects and before
  the generated rules (whose heads are not candidates). With `byContra`, `addContra` runs last, after trimming, so that
  every proposition position gets a rule, the premises of rules and excluded-middle clauses included; k_g has origin
  `.builtin .byContra`, h_g `.localHyp F_g 0`.
- **Encoder** (`Encode.lean`). Without contradiction rules, nothing is allocated or emitted differently. With them:
  - rs is allocated when J > 0 or there is a contradiction rule; a new literal rp(β) per node (after 9b's literals);
  - family "15 contradiction (resume through ¬tgt)": cl(α, h) ∧ y(α, β, 0) ⇒ rp(β); rp(β) ∧ y(α, β, 0) ⇒ ∨_h cl(α, h);
    rp(β) ⇒ ∨_α y(α, β, 0); rp ⇒ rs; with J = 0 also rs ⇒ rp; with J > 0, 9b's rs ⇒ ∨ r is widened to ∨ r ∨ rp;
  - the u-rule's ¬rs condition and the eigenvariable constraint's condition use `J > 0 || hasContra`;
  - the parent link of h_g's premise copies the clause frame's slots that the resumed node reads (below(g), eig(g) and
    what g's re-entry positions read), so that eig(g) is always linked;
  - 9c's sb is carried along the edge: cl(α, k_g) ∧ y(α, β, 0) ∧ sb(α, g, b) ⇒ sb(β, g, b), and cl(δ, h_g) ∧ u(δ, β) ∧
    y(δ, π, 0) ∧ sb(β, g, b) ⇒ sb(π, g, b);
  - the node bounds are unchanged in code (both fixpoints relax from infinity, so the new cycle is handled).
  - Mutation options: `contraLinkMutant` (the resume premise's parent link dropped), `contraScopeMutant` (h_g's clause
    u ∧ cl ⇒ gp(γ, F_g) dropped), `contraSbMutant` (the two sb clauses dropped).
- **Decoder** (`Decode.lean`). k_g: `@Classical.byContradiction T pm` with `pm : (T → False) → False`, F_g's node
  introducing the one binder. A prepass maps each premise child π of h_g to α, the parent of h_g's introducer: π is
  replayed with no binders, α's slot values and α's statement. `.em k`: `Classical.em p₀` (the mutation: `¬p₀`), with
  p₀ the recorded expression with its free variables replaced by their values at the clause's introducer. Those values
  come from a per-node map built during replay (only when there are excluded-middle clauses): a node's own binders, the
  clause values of its parent for its Env, a case child's copies (the parent's clause values) and its `∃` eigenvariable,
  a re-entry child's fields, and α's map for π.
- **Reference** (`Reference.lean`). `attempt` also tries g's contradiction rule (the built-in clause with `contra = g`,
  under g's instance), and the premise of a `resumes` clause is proved by `attempt` on g at the instance of the node that
  applied the rule (the clause's Env, sb marks included), in the current context and scope.
- **Harness.** `eval_run`: `byCases` and `byContra` in `SOLVE_BY_SAT_EVAL_FLAGS`; records `em_candidates`, `em_scopes`,
  `em_left_out`, `contra_rules`, and when proved `em_used`, `contra_used`, `not_tgt_used`; an internal compile error
  counts as a bug when either option is on; run kind `bench4`; size setting `rwtrimcasesbcc` (9b's `rwtrimcases` with
  both options). Driver: `m9b2_stop`, exit 18 with `SOLVE_BY_SAT_EVAL_M9B2=<expect.jsonl>`, `m9b2-selftest`.
- An internal error while making an excluded-middle clause is raised as an internal error, never recorded as a
  candidate left out (found in review before the commit; `addEmClauses`).
- Commit `814b720` (the library).

#### Step 6: the tests

- **Off-switch** (`Test/m9b2_offswitch.sh`, in `run_all.sh`): 8c-1's 54 encodings byte-identical
  (`m8c1_offswitch.sh`), and `eval_run dimacs9a eval/m9a4/specs_offswitch.jsonl DIR N rwtrimcasesindpf` (every earlier
  milestone 9 option on: iffEq, rewrite, rewriteTrim, cases, induction, inductionProofFields) at N = 3 and N = 5 gives
  the 40 DIMACS files of the code before 9b-2 byte for byte: `eval/m9b2/offswitch_md5.txt`, made by `eval_run` in a
  worktree at `949c5fb`; that worktree also reproduced 9c-2's fixture `eval/m9c2/offswitch_md5.txt`. Both PASS. (N = 5 is
  added to 9c-2's N = 3, so that the bigger encodings are compared too.)
- **Lean tests** (`Test/M9b2Lean.lean`, in `run_all.sh`; each at its least N with the bounds model check, kernel-checked,
  with a minimality check at N − 1 and a check that it fails at N with its option set to `false`):
  - by contradiction: `¬¬A → A` at 4; `(¬B → ¬A) → A → B` at 5; `a ≤ b` from `¬ b < a` with `Nat.lt_of_not_le` at 5;
  - by cases: `(A → B) → (¬A → B) → B` at 6; a split on `x ≤ y` with `Nat.lt_of_not_le` at 7; a split on `a = b` at 6;
    with `rewrite`, `P b` from `P a` and `a ≠ b → P b` at 8;
  - fix A: `C` from `∃ x, Q x → C` and `∀ x, ¬ Q x → C`, with `cases` and `byCases`, at 7: the split is on `Q x`, the
    excluded-middle clause local to the case position of the `∃`; no proof with `byCases := false`;
  - an induction inside a contradiction (6.13): `∀ n, P n` from `P 0` and `∀ n, ¬ P (n + 1) → ¬ P n`, with `induction` and
    `byContra`, at 7: the step is proved by contradiction and `¬tgt` resumes the re-entered goal;
  - the terms of `¬¬A → A` (`Classical.byContradiction fun x => a fun a => x a`) and of the split
    (`Or.elim (Classical.em B) …`) by `#print`;
  - the axioms (`Lean.collectAxioms`): a proof with both options off depends on no axiom; each of the nine proofs above
    depends on `Classical.choice` (and `#print axioms` shows `[propext, Classical.choice, Quot.sound]`);
  - the mutations at the Lean level, each a decoder rejection: `em` (on `split_basic`: case 1's hypothesis is `B →
    False`, not `B`), `link` (`P a` from `hc : P c`: the resumed premise is `P c` without the link; no proof at 6
    unmutated), `scope` (`¬¬A → A`: `¬tgt` applied outside F_g, its introducer has no parent).
- **Differentials** (`Test/M9b2Diff.lean`, `test_m9b2diff 600 4`, in `run_all.sh`): 9b's generator with negations (a
  clause `¬A`, a goal `¬B`, `¬¬B`, a root target `False` with a hypothesis), each forest in three variants (em,
  contra, both), encoder against `Reference` at N = 1 to 5. Result: `1800 forests, 9000 comparisons, 1820 provable;
  excluded-middle clauses: global 2429, local to a goal position 943, local to a case position 487; proofs using:
  excluded middle 40 (one local to a case position: 2), a contradiction rule 159, both 3, ¬tgt's resume 71, two nested
  rules 4; 0 mismatches`; node bounds on models 0 violations. The coverage check (each kind of proof found at least
  once) was written with the test; at 40 seeds the case-local split was not yet found, at 600 it is.
- **Mutation checks** (forest level): `link` 260 mismatches, `scope` 717. **sb** (6.13), on a hand forest (root
  `P(n)`, `Pz`, `Pss: P(s x) ← P(x)`, 9c's rule on n, g's contradiction rule): the CNF plus "a node resumes, through
  `¬tgt(g)`, a re-entry child of the rule and applies the rule there" is satisfiable with `contraSbMutant` at 2 of the
  N from 1 to 9 and never without it; encoder and reference agree on that forest at N = 1 to 8. All PASS. With the
  three tactic-level rejections above, every mutation of 6.12 and 6.13 is caught.
- **The Lean suite** with both options on (`Test/m9b2_lean.sh`, in `run_all.sh`): 9c-2's script over 9c-2's files plus
  `Test/M9b2Lean.lean`, "off" every option at its default, "on" `byCases` and `byContra`.
  - **Deviation: heartbeats (the owner's decision, 6 December 2026).** At 800000 in both settings (9c-2's value, named by
    the 9b-2 prompt), the script reported FAIL: `Test/M9Lean.lean` had 93 calls off and 92 on. The missing one is
    `m9b_nested` (948:2, `(A ∨ B) ∨ C → C ∨ B ∨ A` with `cases` at N = 9; least 9 off): with both options on it gets 7
    excluded-middle clauses and 24 contradiction rules (with 9b's 15 `Or.elim` clauses, 30 case positions), and the
    tactic runs out of heartbeats at `transform` (at 800000 also without `outcomeLog`, so in the tactic itself). It needs
    between 1600000 (timeout) and 3200000 (proved at least 9, 890 s); with no limit, proved at least 9 in 848 s. The
    other 207 calls at 800000: 81 proved at the same least N, 0 lower, 0 higher; 6 expected failures that became
    proofs (`M9b2Lean.lean`'s "without the option" checks at 161, 166, 171, 176, 182, each proved by the other option
    since `-D` sets both, and the `em` mutant at 222, proved by contradiction); 113 no proof in both; 7 other errors in
    both; 1 other outcome changed (the `ihPrem` mutant of `M9c2Lean.lean` 195, a decoder rejection on another skeleton).
    The "on" half took 1 h 25 min, the "off" half 22 min; the script's output is kept in
    `eval/m9b2/lean_suite_800k_hb.log`. The owner's decision: both settings at 3200000; the rule is
    unchanged; no other test and no default changes; and a profile of `m9b_nested` in both settings (below).
- **The profile of `m9b_nested`** (the owner's request; `Test/M9b2Profile.lean`, output in
  `eval/m9b2/profile_m9b_nested.txt`; the tactic's steps at N = 9 with `cases`, no heartbeat limit; heartbeats in
  thousands):

  | | off | `byCases`, `byContra` |
  | --- | ---: | ---: |
  | compile | 5 ms, 17 | 24 ms, 119 |
  | encode | 14.8 s, 49,932 | 420.8 s, 1,415,010 |
  | solve | 2.9 s, 6,594 | 122.2 s, 188,826 |
  | decode | 4 ms, 10 | 6 ms, 13 |
  | total | 17.7 s, 56,554 | 543.0 s, 1,603,970 |
  | goal positions, clauses, case positions | 6, 12, 4 | 49, 118, 30 |
  | elimination clauses, excluded-middle clauses, contradiction rules | 3, 0, 0 | 16, 7, 24 |
  | CNF variables, clauses | 14,107, 147,843 | 576,431, 4,375,285 |
  | family 5 decomposition | 69,273 | 3,401,991 |
  | family 6 links | 44,396 | 456,462 |
  | family 4 matching | 10,852 | 340,390 |
  | family 13 case and resume links | 17,292 | 141,048 |
  | family 15 contradiction | – | 361 |

  The cost is the encoding (88% of the heartbeats), and in it the decomposition clauses of the many new atoms: the 7
  candidates (`A`, `B`, `C` and the four disjunctions), each with two case positions over three-variable frames, and
  the 24 contradiction rules with their 24 positions `F_g`. The solver call is 2 minutes. (The tactic's own call needs
  more than this total, between 1.6 and 3.2 million: the elaborator's work around it.)
- **A weaker early exit with `byCases` (a fact, not a bug).** In the "on" setting, `Test/M8C1Lean.lean`'s
  `∃ n : Nat, n = 1` at N = 1 fails by the solver instead of by R1's early exit ("every proof has at least 2 nodes"),
  so its `verbose` guard differs; the outcome (no proof at 1) is the same. The cause is `byCases` alone (`byContra` and
  `cases` alone keep the early exit): the root target is a candidate, and case 1 of its split has the case hypothesis
  `∃ n, n = 1`, a clause local to a case position that resumes the root. R1's s(g) is one bound per goal position,
  over every node with gp(β, g), resumed case children included, so s(root) becomes 1. The bound stays sound and only
  weaker; it is 9b's definition of the bounds, unchanged.
- **Driver stop rules** (`m9b2-selftest`, in `run_all.sh`): 33 hand-made cases and the stop line of every code, 41
  of 41 pass.

#### Step 6: `run_all.sh`, and a bug it found

- `Test/run_all.sh` on `5d4f47f` (12:40 to 23:42, 661 min): **exit status 1** (`eval/m9b2/run_all_step6.log`). Every
  part before 9b-2's passed; in the 9b-2 block the off-switch, `test_m9b2diff`, `M9b2Lean.lean` and the stop rules
  passed, and the Lean suite failed: `FAIL on Test/M9Lean.lean: a decoder, internal or model-check error`.
- **The bug.** M9Lean 1091 (`liberalFix9a5`: `∃ n, l[n]? = some a` from `a ∈ l` with `List.getElem_of_mem`, `cases`
  and the liberal rules, N = 1) gave, with `byCases`, `solve_by_sat: internal: the excluded-middle clause of
  ∃ h : ?i < List.length.{?u_1} ?l, … has the case hypothesis ∃ h : ?i < List.length.{u_1} ?l, …`. The candidate
  comes from the case hypothesis of `List.getElem_of_mem`'s `∃`; a case position copies the constant's universe
  variables as it copies its term variables, so the template has the level variable `?u_1`. `recordAtom` kept the
  expression and its local context but not the `levelMap` in force, so `addEmClauses` compiled `p ∨ ¬p` with the
  universe as the fixed level `u_1`, and its check (the case hypothesis is the candidate) refused it. Before the step 5
  review's change (an internal error is raised, not recorded as a candidate left out) the candidate would have been
  left out without a word. At 800000 heartbeats the suite did not reach this call (`M9Lean.lean` stopped at
  `m9b_nested`'s timeout), so the first suite run did not show it.
- **The fix** (compiler and decoder, nothing in the encoder; `33b400d`): `recordAtom` keeps the `levelMap`, and
  `addEmClauses` compiles under it, so the clause's template is the candidate's. `EmInfo.levelParams` lists the
  universe parameters of `p` that are level variables. The decoder gives them fresh level metavariables before the
  values go in, and `Lean.Meta.check p₀` fixes them from the values' types. With `byCases` off nothing changes
  (`recordAtom` returns at once).
- **Tests** (`Test/M9b2Lean.lean`): the goal of M9Lean 1091 with `byCases`: no proof at 1, as without it (before the fix:
  the internal error). `m9b2_split_level`: a split on `x = a` local to the case position of `lvlEx a` (a constant with a
  universe parameter), the level variable's value fixed at the decoder (`?u := 0`), kernel-checked, with `#print`
  pinning the term, and no proof at 9 without `byCases`. **It is not at its least N, a deviation from the step 6 rule
  for the other tests:** at 7 the proof splits on the root target `Goal9b2`, and such a split is possible wherever the
  case's split is, at no more nodes, so no goal of this kind has the case's split at its least N. The test is at 8,
  where the solver's proof is the case's split.
- The Lean suite at 3200000 in that run (before the fix): 301 calls; 107 proved at the same least size, 1 lower
  (`M9Lean.lean` 350: 5 off, 4 on); 9 expected failures that became proofs (M9b2Lean's six, and M9Lean 347, 385 and
  1028); 168 no proof in both; 14 other errors in both; 2 other outcomes changed (the bug above, and M9c2Lean 195's
  mutant message, as at 800000). `m9b_nested` now runs to the end in both settings.
- **The rerun.** The fix changes only what runs with `byCases` on. The parts of `run_all.sh` before the 9b-2 block
  run with both options off, so the block is rerun alone on the fixed code (`eval/m9b2/run_9b2_block.log`; the lines
  of `run_all.sh`, verbatim). The whole of `run_all.sh` runs again at step 9 for the end record.
- **The rerun's result** (`bd920ac`, 23:52 to 02:10, 137 min): **exit status 0**. Off-switch 54/54 and 40/40;
  differentials and mutations as above; `M9b2Lean.lean` passes; the Lean suite: 304 calls, 108 proved at the same least
  size, 1 lower (M9Lean 350), 10 expected failures that became proofs (the earlier nine, and `m9b2_split_level`'s check
  without `byCases`, proved at 7 by `byContra`, which the "on" setting also sets), 170 no proof in both, 14 other errors
  in both, 1 other outcome changed (M9c2Lean 195's mutant message): PASS; the stop rules 41 of 41.

#### Step 7: the evaluation's setup (before any run)

- **Group F3 is empty** (`python3 Test/m9b2_setup.py inputs ../m7-data`, E5's own code on `m7-data`, whose E5 3A-only
  population (522, 946) and 9c's F2 (157, 39) it reproduces first). Of the population (2588 Tier A, 1867 Tier B), the
  goals with a classical constant among their E5 obstacles are 128 (Tier A: `Decidable.byContradiction` 122,
  `Decidable.not_not` 5, `Classical.byContradiction` 3) and 79 (Tier B: `Decidable.byContradiction` 68,
  `Decidable.not_not` 11). Every one of them also has an obstacle out of reach, other than the classical constants:
  mostly `of_decide_eq_true` (123 in Tier A, 68 in Tier B: the `decide` and `omega` proofs that bring
  `Decidable.byContradiction`), then `ite_eq_left`, `ite_eq_right`, `dite_eq_right`, `dite_eq_left`, `Lean.Omega.*`.
  In E5's fixed table the four `byContradiction` and `byCases` constants are in family 1, and `Classical.em`,
  `Decidable.em`, `Classical.not_not` and `Decidable.not_not` are out of reach; admitting those four would add only 2
  Tier B goals. So F3's population is **0 in Tier A and 0 in Tier B**. The goals are listed with their classical
  constants and out-of-reach obstacles in `eval/m9b2/inputs/classical_population.jsonl`.
- **The owner's decision** (6 December 2026): F3 is recorded as pre-registered with its population of 0 per tier, the
  reason stated here and in EVAL9B2.md; no substitute group. B4, B and R are run, with R's sizes and the `byCases`
  candidate counts as planned (the sizes of 6.12 are for R only, since F3 has no specs).
- `sample_F3.tsv` is empty: md5 `d41d8cd98f00b204e9800998ecf8427e`. Inputs (`eval/m9b2/inputs/MD5SUMS`): population
  files from m7-data's `eval/report.py` (md5 `2eb319c3b889dfb73baa035fb4a98713`) and `eval/m8_families.json`
  (`24b74f9310c135e5c1f7ca58d489e51b`).
- **Specs and expectations** (`python3 Test/m9b2_setup.py specs`): `specs_B4.jsonl` (24, run kind `bench4`, from the
  committed `bench4.jsonl`, whose md5 it checks), `specs_B.jsonl` and `specs_R.jsonl` (9b's 40 and 400), and the
  stop-rule expectations `expect_B4.jsonl` (mode plain), `expect_B.jsonl` and `expect_R.jsonl` (mode regr, each with
  the spec's record in 9a-5's `strict_B` or `strict_R`). md5: `specs_B4` `89b0ac8366e942aa4d0395ca6f9f9b32`, `specs_B`
  `e8878e087e07f65ca3260196fbb072fa`, `specs_R` `2002f1dd3d2bf14db4c7c4b8b9f5d942`, `expect_B4`
  `c1e34125cf30454d39f618891018af15`, `expect_B` `eb84dbe28412a2ad0b4c74dc93f8fe55`, `expect_R`
  `8948c35aed6f98801b94508e7a6ac3f6`.
- **The parts** (`Test/m9b2_run.py`; 10 GB, the limits of 6.8, nodeBounds, exclusivePairs and rewriteTrim on):
  `B4_off` (every milestone 9 option off), `B4_bcc` (byContra, byCases), `B4_rwcbcc` (iffEq, rewrite, cases, byContra,
  byCases), `B4_rwcbcci` (the same with induction), `B` and `R` (9b's iffEq, rewrite, cases with byContra, byCases).
  Sizes: R at N = 5 in `rwtrimcases` and `rwtrimcasesbcc`.

#### Step 7: the runs

- The pilot (5 runs per part, `2dc0455`): no stop; projection 3.3 h of runs (6.12's bound: 48 h), so the full run
  started detached at 02:16 on 7 December (`Test/m9b2_full.sh`). R ran at about twice the pilot's time per run. Runs,
  sizes and the final `check` ended at 09:57 with **1336 records and 0 stops** (`1d7b8be`).
- **Outcomes** (EVAL9B2.md): B4 with every option off 0 of 24; with `byContra` and `byCases` 15; with `iffEq`,
  `rewrite`, `cases` too 19; with `induction` too 21. All 8 contradiction goals, 7 of 8 splits (`split_eq_trichotomy` a
  timeout), 6 of 8 combined goals (`mixed_split_rewrite` and `mixed_split_exists` timeouts). Each proof at its hand
  count, except `split_em` at N = 1 (hand count 6): its target `A ∨ ¬A` is the head of its own excluded-middle clause.
  B 21 of 40 (9a-5: 29), 21 at the same N, 8 lost to timeouts. R 187 of 400 (9a-5: 196): 186 at the same N, 10 lost to
  timeouts, 1 gained (`main:A/Int.le_of_add_le_add_left`, N = 8); no R proof uses a split or a contradiction rule.
  Candidates per spec in R: median 2, at most 25; 33 left out, each because it mentions a hypothesis. Contradiction rules
  per spec in R: median 15, at most 172.
- **Sizes at N = 5** (R, `rwtrimcases` against `rwtrimcasesbcc`, 400 of 400 measured in both): ×3.465 in all, median
  ×2.467 per spec; the largest relative growth in families 12 and 13 (×63), 11 (×5.2), 6 (×4.5), 5 (×4.0). R1's early
  exit: 2 specs in 9b's setting, 0 with the options (the maximum ratio, ×217543,
  `main:B/Std.WP.Id.instLawfulWPMonadAttach/3`, is one of them: 1 clause, then 217,543 with s(root) = 1).

#### Step 8: the report

- `python3 eval/m9b2/report.py` → `eval/m9b2/EVAL9B2.md` (`764f953`): written three times, byte-identical (md5
  `2455c65e6220…`), twice under `PYTHONHASHSEED` 1 and 12345; with the runs moved away it prints the missing files and
  exits 1, writing nothing. Sections: the groups; F3 (empty, with the 207 goals, their classical constants and their
  out-of-reach obstacles); outcomes; proved at N; rules used; B4 goal by goal and by area; candidates and contradiction
  rules per spec, with the reasons for candidates left out; clauses per family; B and R against 9a-5; and the profile
  of `m9b_nested` (the owner's request). Added after the data, before the commit: the reasons for candidates left out,
  the early-exit counts and the profile section (the draft lacked them).

#### Step 9: the end record

- `Test/m9b2_end.sh` → `eval/m9b2/run_all_end.log`: **`run_all` exit status 0**, started 2026-12-07 11:23, ended 21:16,
  592 min, tree `764f953` (clean). Every section passes, the 9b-2 ones included: off-switch 54/54 and 40/40, the
  differentials (0 mismatches in 9000; mutations link, scope, sb), `M9b2Lean.lean`, the Lean suite at 3200000
  heartbeats (304 calls, PASS: 108 at the same least N, 1 lower, none higher, no proof lost), the stop rules 41/41.

Regression: `Test/run_all.sh` (milestones 0 to 9b-2) exit status 0 on 7 December 2026, 592 min, tree `764f953`
(`eval/m9b2/run_all_end.log`).

## End of milestone 9: the defaults (M9_PLAN 6.14)

The first part of the close of milestone 9: amendment 6.14's decisions 2 and 3 (`iffEq`, `rewrite`, `cases` on by
default; `inductionProofFields` follows `induction`; instance binders never `induction` candidates), after every test
is pinned to the options it was written for. Plan: step 1 the amendment (`5f32288`, md5 `b4e06882…`); step 2 the pins,
checked by the whole of `run_all.sh` before any default changes; step 3 the defaults; step 4 the tests and the
measurement; step 5 this section's end.

#### Step 2: pinning the tests

- **How.** The tactic reads the options `solve_by_sat.*`; the harness and the test executables build `CompileOptions`
  values and call `compile` directly. Both are pinned to the values before 6.14 (every milestone 9 option off,
  `eqTrans` and `rewriteTrim` on, `inductionUsing` empty).
  - `Test/Pin.lean` (new, in lib `TestUtil`): the command `pin_option solve_by_sat.X v`, which sets an option for the
    rest of the file **unless it is already set**, and `SolveBySat.Pin.m9Off`, the compiler options of those values.
    A plain `set_option` at the top of a file would not do: the Lean suites of `run_all.sh` switch one option with `-D`
    (`m9a1_lean.sh` `iffEq`, `m9a2_lean.sh` `rewrite`, `m9a4_lean.sh` `rewriteTrim`, `m9b_lean.sh` `cases`,
    `m9c_lean.sh` `induction`, `m9c2_lean.sh` `inductionProofFields` and `inductionUsing`, `m9b2_lean.sh` `byCases`
    and `byContra`), and a file's `set_option` overrides `-D`; `pin_option` leaves an option given by `-D` alone
    (checked: `getOptions` contains an option set by `-D` and not one left at its default).
- **The Lean test files**, each with `import Test.Pin` and twelve `pin_option` lines after its imports (`iffEq`,
  `rewrite`, `rewriteLiberal`, `rewriteMiddle`, `cases`, `induction`, `inductionProofFields`, `byCases`, `byContra`
  false; `eqTrans`, `rewriteTrim` true; `inductionUsing` ""): `Test/M2.lean`, `M3.lean`, `M4Lean.lean`, `M5Lean.lean`,
  `M7Lean.lean` (also its `solveCore` checks, which read the file's options), `M8C1Lean.lean`, `M8Probe.lean` (also the
  probe tactic of `M8Rules`, which calls `solve_by_sat` in the file's scope), `M9Lean.lean`, `M9a5Lean.lean`,
  `M9cLean.lean`, `M9c2Lean.lean`, `M9c2Fix.lean`, `M9b2Lean.lean`, `SynthTactic.lean`. A call or `set_option … in`
  that sets an option itself keeps doing so; the suites' `-D` keeps switching it. So the shell scripts of `run_all.sh`
  are pinned through the files and need no change.
- **The executables**, each `compile` with the default argument now given `SolveBySat.Pin.m9Off`: `Test/Bench.lean`
  (45), `CountOnly.lean` (23), `EvalPool.lean` (82, 110, 114, 115), `M8Rules.lean` (228), `EvalScaling.lean` (55, 58),
  `M8DiagTest.lean` (193, 213), `EvalNumerals.lean` (196, 202, 278, 280, 307, 308, 331, 332, 391).
- **The harness** (`Test/EvalRun.lean`): `evalCompileOptions` already sets every milestone 9 option from
  `SOLVE_BY_SAT_EVAL_FLAGS` (absent: off), so every recorded run's options were explicit; pinned besides: the
  `compile` calls at 835 and 894, 9a-1's `iffeq-count` (`{ m9Off with iffEq := true }`), 9a-2's `rules9a`
  (`{ m9Off with iffEq, rewrite, rewriteTrim := false }`), `specForest`'s default (`m9Off`) and 1162's `rw.getD m9Off`.
  The size and diagnosis settings of `settings9a` (`none`, `rw`, `rwnt`, `rwtrim`, `rwtrimcases`, `rwtrimlib`,
  `rwtrimcaseslib`, the three `rwtrimcasesmid…`, `rwtrimcasesind`, `rwtrimcasesindpf`, `rwtrimcasesbcc`) were
  structure literals over `{}`: each is now `{ m9Off with … }` (found after the check run had started; it was stopped
  10 minutes in and restarted with them). `Test/eval_driver.py` only passes the variable; it needs no change.
  `Test/M9b2Profile.lean`: `{ m9Off with cases … }`. `Test/M9Lean.lean`'s liberal-fix check (its `CompileOptions`
  literal): `{ m9Off with … }`.
- **Not pinned, deliberately:** the guards of the defaults (`#guard !(CompileOptions.iffEq {})` in `M9Lean.lean`, and
  the same for `rewrite`, `induction`, `rewriteMiddle`, `inductionProofFields`, `inductionUsing`, `byCases`,
  `byContra`): they test the structure's defaults, which step 3 changes by decision; they are updated there. The
  forest-level differentials (`test_m9diff` to `test_m9b2diff`) and the milestone 0 to 5 executables build forests
  and encodings without the compiler's options.
- **The check** (`eval/m9end/run_all_pinned.log`): the whole of `run_all.sh` on `4920f35`, the defaults unchanged:
  exit status 0, 596 min (started 7 December 22:01:58, ended 8 December 07:58:42). Against `fcc65dd`'s end record
  (`eval/m9b2/run_all_end.log`): the same 841 lines in the same order; once times and source positions are
  normalized, the only difference is the name of `m9a2_lean.sh`'s temporary log directory. Every source position
  (283 of them, in 10 files) is exactly 16 lines lower: the pin block (`import Test.Pin`, a blank line, two comment
  lines and twelve `pin_option` lines). The build has 118 jobs against 115 (`Test.Pin`). So pinning changed no
  result.

#### Step 3: the defaults (`0450702`)

- **Decision 2.** `CompileOptions` defaults: `iffEq`, `rewrite` (the strict selection, with `eqTrans` and
  `rewriteTrim`, both already on) and `cases` **on**; `rewriteLiberal`, `rewriteMiddle`, `induction`, `byCases`,
  `byContra` off; `inductionUsing` empty. `inductionProofFields` is now an `Option Bool`, `none` by default, and
  `CompileOptions.proofFields` (`inductionProofFields.getD induction`) is what the compiler (`compileInductions`), the
  decoder (`analyzeAlts`) and the harness's records read. The tactic option `solve_by_sat.inductionProofFields` stays
  a `Bool` (`defValue := false`, as before); `compileOptionsOf` gives `none` when the option is not set
  (`Options.contains`) and `some b` when it is (by `set_option`, `-D` or `(inductionProofFields := b)` in the call).
  The `register_option` defaults of `iffEq`, `rewrite` and `cases` are the structure's, so they are now true too.
- **Decision 3.** `inductCandidate` first asks `isClass?` of the binder's type: a class is never a candidate, with
  the reason "it is an instance binder (its type is the class C): never an induction candidate (M9_PLAN 6.14)", which
  `verbose` prints as a note ("induction: no rule on inst: …") and in the summary line. It replaces 6.11's narrower
  rule (only an instance's proof-field case analysis was refused, `isInst`), which is removed.
- **The docstring** of `solve_by_sat`: a table of every option with its default (with `nodes`, `nodeBounds`,
  `exclusivePairs`, `verbose`), a paragraph "Classical options" (`byCases` and `byContra` make proofs classical,
  depending on `Classical.choice`; every other option is constructive, and the defaults add at most `propext`), and
  the testing-only options named. The option descriptions of `iffEq`, `rewrite`, `cases`, `induction` and
  `inductionProofFields` say the same.
- **Nothing else changed.** The tests that change with the defaults, by decision and not weakened:
  - the guards on the defaults state the new ones, each with a comment: `Test/M9Lean.lean`'s
    `CompileOptions.iffEq {}`, `rewrite {}`, `cases {}` and the three options' `defValue`; `Test/M9c2Lean.lean`'s
    `(inductionProofFields {}).isNone` and `!(proofFields {})`;
  - **deviation:** `Test/M9c2Fix.lean`'s 6.11 test of an instance binder (`[Pointed α]`, a class with a proof field)
    expected 6.11's reason; it now expects 6.14's. The binder still gets no rule, and the CNF (1110 variables, 5191
    clauses) and the proof (`h`, 1 node) are the same; only the text of the reason changed;
  - the harness carries the `Option`: `Pin.m9Off` has `inductionProofFields := some false`, `evalCompileOptions`
    `some (flag present)`, `rwtrimcasesindpf` `some true`, and the record `induct_proof_fields` is `proofFields`.
- **Checked at the commit:** the 13 pinned Lean files pass with the new defaults (M2, M3, M4Lean, M5Lean, M7Lean,
  M8C1Lean, M8Probe, M9Lean, M9a5Lean, M9cLean, M9c2Lean, M9c2Fix, M9b2Lean), and every off-switch script passes,
  byte-identical, with the options set off explicitly: `m8c1` 54 of 54; `m9a4`, `m9b`, `m9a5` 20 of 20; `m9c` and
  `m9c2` 54 and 20; `m9b2` 54 and 40 (the 20 specs at N = 3 and 5). The `m9c2` and `m9b2` sets run with `induction`
  on; none of their specs has an instance binder, so decision 3 changes none of them.

#### Step 4: the tests and the measurement (`a382c40`)

- **`Test/M9Defaults.lean`** (new; not pinned, since it tests the defaults themselves; in `run_all.sh`, last):
  - the defaults: `#guard`s on `CompileOptions {}` (every milestone 9 option, and `proofFields` with `induction` on
    and off, set and unset) and on `compileOptionsOf {}` (an unset option) and with `inductionProofFields` set false;
  - with the bounds model check on, a plain `solve_by_sat [] (nodes := N)` through each option on by default, at its
    least N, with the no-proof error at N − 1 and at N with the option set off in the call: `iffEq` (`A = B` from
    `A ↔ B`, N = 1), `rewrite` (`P b` from `a = b` and `P a`, N = 4), `cases` (`C` from `A ∨ B`, `A → C`, `B → C`,
    N = 5). The prompt writes `solve_by_sat [H]`; these goals need no constant, so `H` is empty;
  - `inductionProofFields` follows `induction`: 9c-2's `Fin` goal (`hq` needs the proof field `isLt`) is proved with
    `(induction := true)` alone at N = 3; not at 2; not at 3 with `(inductionProofFields := false)` in the call, nor
    with `set_option solve_by_sat.inductionProofFields false`, nor without `induction`;
  - decision 3: the goal `∀ {α} [Inhabited α] (P : α → Prop), (∀ x, P x) → P default` compiled with `induction`
    (`Inhabited` is a structure with one data field, which 9c's candidate test accepted): no induction clause, the
    reason in `inductLeftOut`, and the note; and through the tactic with `verbose`, its whole output under
    `#guard_msgs` (the note, the summary "induction: 0 rules; no rule: inst: …", the proof `h`);
  - `collectAxioms` on the four proofs (`d_iffEq`, `d_rewrite`, `d_cases`, `d_fin`): no `Classical.choice`, nothing but
    `propext`; `#print axioms d_iffEq` is `[propext]`.
- **Testing-only additions for the measurement** (they change no result of any other test):
  - `pin_option` does nothing when the environment variable `SOLVE_BY_SAT_NO_PINS=1` is set, so the pinned files run
    with the tactic's own defaults. `-D` cannot stand in: it can only set an option, and an unset
    `inductionProofFields` is what follows `induction`.
  - With `solve_by_sat.outcomeLog` set, each call also logs `# heartbeats K`: `IO.getNumHeartbeats` from the start of
    `solveCore` (or of the elaborator, when the call fails) to the outcome, before the least-N search, divided by
    1000 (the unit of `maxHeartbeats`). Every suite skips lines containing `" # "` (m9a4 reads only `" # rules "`).
- **The off-switches:** checked at step 3's commit (above) and again by `run_all.sh`.
- **`Test/m9end_lean.sh`, the measurement** (`eval/m9end/lean_suite/`, `SUMMARY.txt`; 8 December 2026, 08:15 to
  09:20). The Lean suite of 9b-2 (12 files), in two settings, both at Lean's default 200000 heartbeats (a file's own
  `set_option maxHeartbeats` keeps its value: R1e in M7Lean, and M9a5Lean, M9cLean, M9c2Lean, are at 0), both with
  the bounds model check: **off**, every milestone 9 option off by `-D` (as before 6.14); **defaults**,
  `SOLVE_BY_SAT_NO_PINS=1` and no `-D`. A call that sets an option keeps it in both. Result:

  ```
  306 calls: 107 proved at the same least N, 2 lower, 0 higher; 4 gained; 0 lost; 172 no proof in both;
  19 other outcomes the same in both; 2 other outcomes changed
  ```

  - **Gained 4:** `M2.lean:122` and `:136` (`(1 : Nat) = 1` from a hypothesis that gives no clause: no proof at 3
    off, proved at 1 by the rewriting core's `Eq.refl`); `M7Lean.lean:143` and `:151` (R2a and R2b through `solveCore`
    at N = 3: no proof off, proved at 3). **Lower 2:** `M7Lean.lean:139` and `:147` (the same goals at N = 4: least 4
    off, 3 with the defaults). These are the pinned files' expected outputs, which the pins keep.
  - **Lost 0, to heartbeats or to time:** no call lost a proof, and no log has a heartbeat error.
  - **Changed 2,** both under a testing mutation (`M9b2Lean.lean:287` and `:314`): the mutation is caught in both
    settings (the decoder fails on a satisfiable CNF, as the test expects); only the skeleton differs.
  - **Time:** 1087 s off, 2762 s with the defaults. Nearly all of the difference is M7Lean (143 s against 1668 s):
    R1e, `List.getLast_eq_head_reverse` at N = 5 and 4, under its own `maxHeartbeats 0`.
  - **The 10 most expensive calls** (heartbeats in thousands, before the least-N search):

    | off | | defaults | |
    | --- | --- | --- | --- |
    | 940474 | M9a5Lean:43 proof 4 | 3870173 | M7Lean:105 proof 5 (R1e) |
    | 341116 | M9c2Lean:236 proof 4 | 1851815 | M7Lean:111 no proof 4 (R1e) |
    | 305996 | M7Lean:105 proof 5 | 940474 | M9a5Lean:43 proof 4 |
    | 267535 | M9cLean:62 proof 7 | 341167 | M9c2Lean:236 proof 4 |
    | 198904 | M9cLean:157 no proof 7 | 267521 | M9cLean:62 proof 7 |
    | 175754 | M9cLean:115 no proof 6 | 210915 | M9cLean:49 proof 6 |
    | 145162 | M7Lean:111 no proof 4 | 198911 | M9cLean:157 no proof 7 |
    | 90508 | M9a5Lean:61 proof 8 | 175760 | M9cLean:115 no proof 6 |
    | 75481 | M8Probe:60 proof 5 | 116446 | M9cLean:100 no proof 5 |
    | 65154 | M9b2Lean:80 proof 8 | 90508 | M9a5Lean:61 proof 8 |

    Every call above 200000 runs under its file's `maxHeartbeats 0`; under Lean's default limit each would fail in
    both settings. The defaults raise the cost of calls that do not need them: R1e (three constants, two of them
    equations) costs 12.6 times its heartbeats off (3.87 million against 0.31 million at N = 5), and M9cLean:49 (with
    `induction`) 3.4 times (0.21 million against 0.06 million, proved at 6 in both). The other expensive calls cost the same in both settings. That is what milestone 10's
    documentation should say the defaults cost.
- **`run_all.sh`** (`eval/m9end/run_all_end.log`): exit status 0, 625 min (8 December 2026, 09:20:49 to
  19:46:23), tree `a382c40`. Against the step-2 check (`run_all_pinned.log`), once times and source positions are
  normalized: the same lines, the same results, and one section more (`== Test/M9Defaults.lean`, which passes
  silently); the only other difference is the name of `m9a2_lean.sh`'s temporary log directory. Source positions in
  `Test/M9Lean.lean` moved by up to 3 lines (step 3's comments on the guards). The off-switches pass (54 of 54, and
  every 20-spec set, byte-identical), and so do the Lean suites of 9a-1 to 9b-2, which run with every option pinned
  except the one each switches.
- `CLAUDE.md`: the new defaults, the rule that tests set their options explicitly (`pin_option`, `Pin.m9Off`), the
  new commands.

Regression: `Test/run_all.sh` (milestones 0 to 9b-2 and the defaults stage) exit status 0 on 8 December 2026,
625 min, tree `a382c40` (`eval/m9end/run_all_end.log`).


## End of milestone 9: spec, archive tag and merge (M9_PLAN 6.15; 8 December 2026)

- **Checks before any edit.** `git pull` on `m9`: up to date at `dccd7a7`. `lake build` and every target of
  `run_all.sh` build. Machine: the cgroup controllers `cpu memory pids` are delegated, `vm.overcommit_memory = 1`,
  `systemd-run --user` and `systemctl --user` work (state "running"), `lean-toolchain` 4.36.0 with its bundled
  CaDiCaL; 31 GiB, 12 threads. md5 before any edit: `M9_PLAN.md` `b4e06882297a…`, `M9_DESIGN.md` `6c59a2447dc8…`, as
  required.
- **Plan.** The status line and amendment 6.15 were added to `M9_PLAN.md` exactly as given (the section text taken
  between the prompt's markers); md5 `bf7e484445d3…`, as required, ending in a single newline. Committed on `m9`
  (`5ec3007`).
- **Spec.** The owner's revised `SPEC.md` (from the claude.ai project) was copied from `~/Downloads/SPEC.md` into
  the working tree's root, replacing milestone 8's (`550956e3c0c2…`); md5 `daa6db0f2677…`, as required. Committed
  on `m9` ("SPEC.md: fold in milestone 9", `ac7e7f9`); `m9` pushed.
- **Archive tag.** `m9-data` (annotated: "Milestone 9 data, archived; the reports under eval/m9a1 to eval/m9b2,
  eval/m9bm and eval/m9end regenerate here") on `ac7e7f9`, the head of `m9`, pushed. Nothing more is committed to
  `m9`. Every report regenerates there byte-identically (checked in a worktree of the tag: the nine `report.py`,
  each exit 0 in 0 to 2 s, and `Test/m9a1_check.py ../m8-data`, exit 0, "both checks pass"; `git status` clean).
- **Merge.** Branch `m9-merge` from `origin/main` (`c3086d1`), `git merge --no-ff --no-commit m9-data`. No
  conflict.
  - *Kept outside `eval/`:* everything from `m9-data` (outside `eval/`, the merged tree differs from the tag only
    in `CLAUDE.md`, rewritten for `main`; `SolveBySat/` is the tag's).
  - *Kept in `eval/`:* everything already on `main`; `eval/README.md` (rewritten for three tags); in each of
    `eval/m9a2/` to `eval/m9b2/` and `eval/m9bm/` its report and `report.py` (`RULES.md`, `EVAL9A.md`, `TRIM.md`,
    `EVAL9B.md`, `MEASURE.md`, `SELECT.md`, `EVAL9C.md`, `EVAL9C2.md`, `EVAL9B2.md`); `eval/m9a1/CHECKS.md` (9a-1 has
    no `report.py`: `Test/m9a1_check.py` writes it); `eval/m9end/lean_suite/SUMMARY.txt`,
    `eval/m9end/run_all_pinned.log`, `eval/m9end/run_all_end.log`; the fixtures below; the new
    `eval/run_all_m9_merge.log`. 37 files under `eval/m9*/` in all.
  - *Fixtures, found by reading every script that `Test/run_all.sh` calls:*
    - the off-switches: `eval/m9a4/specs_offswitch.jsonl` (the 20 specs, read by the six milestone 9 off-switch
      scripts) and the md5 lists `eval/m9a4/offswitch_md5.txt`, `eval/m9b/offswitch_md5.txt`,
      `eval/m9a5/offswitch_md5.txt` (also read by `m9c_offswitch.sh`), `eval/m9c2/offswitch_md5.txt`,
      `eval/m9b2/offswitch_md5.txt`;
    - the stop checks: `eval/m9a3/specs.jsonl` and `eval/m9a3/expect.jsonl` (`m9a3_stopcheck.sh`; the specs also
      `m9a4_stopcheck.sh`), `eval/m9a4/expect.jsonl` (`m9a4_stopcheck.sh`), `eval/m9b/specs_R.jsonl` and
      `eval/m9b/expect.jsonl` (`m9b_stopcheck.sh`);
    - the benchmark manifests `eval/m9b/bench.jsonl`, `eval/m9c/bench2.jsonl`, `eval/m9c2/bench3.jsonl`,
      `eval/m9b2/bench4.jsonl`, kept as the prompt asks (no test reads them; they go with `Test/MathBench*.lean`).
    The other scripts only make scratch directories in `eval/`; the driver's self-tests, the differentials, the
    Lean files and the executables read nothing there (no Lean source names an `eval/m9` path). The other
    `eval/m9*` paths named in `Test/` are in the stage drivers (`m9*_setup.py`, `m9*_run.py`, `m9*_full.sh`,
    `m9*_end.sh`), which are not tests. The run below confirms it.
  - *Removed from the merged tree* (they stay on `m9-data`): 1100 files, 98.86 MB.

| path | files | size |
| --- | --- | --- |
| `eval/m9a1/` | 12 | 0.18 MB |
| `eval/m9a2/` | 120 | 6.14 MB |
| `eval/m9a3/` | 103 | 18.21 MB |
| `eval/m9a4/` | 49 | 2.46 MB |
| `eval/m9a5/` | 96 | 44.60 MB |
| `eval/m9b/` | 90 | 3.47 MB |
| `eval/m9b2/` | 100 | 5.01 MB |
| `eval/m9bm/` | 252 | 5.42 MB |
| `eval/m9c/` | 124 | 6.71 MB |
| `eval/m9c2/` | 104 | 6.47 MB |
| `eval/m9end/` | 50 | 0.19 MB |
| **total** | 1100 | 98.86 MB |

  - Files over 1 MB among them:
    - `eval/m9a2/diag_rw_N5/sections.jsonl` (1.04 MB)
    - `eval/m9a2/diag_rwnt_N5/sections.jsonl` (1.03 MB)
    - `eval/m9a3/inputs/m7-data__final__results.jsonl` (11.04 MB)
    - `eval/m9a3/inputs/m7-data__specs_full.jsonl` (2.31 MB)
    - `eval/m9a5/runs/mid_R/expect.jsonl` (1.11 MB)
    - `eval/m9a5/runs/mid_R/results.jsonl` (1.10 MB)
    - `eval/m9a5/selection/keys.jsonl` (17.74 MB)
    - `eval/m9a5/sizes_N5/results.jsonl` (2.56 MB)
    - `eval/m9a5/sweep/after/results.jsonl` (9.73 MB)
    - `eval/m9a5/sweep/before/results.jsonl` (9.72 MB)
    - `eval/m9b/sizes_N5/results.jsonl` (1.29 MB)
    - `eval/m9b2/expect_R.jsonl` (1.11 MB)
    - `eval/m9b2/runs/R/results.jsonl` (1.11 MB)
    - `eval/m9b2/sizes_N5/results.jsonl` (1.30 MB)
    - `eval/m9bm/runs/lib_R/expect.jsonl` (1.11 MB)
    - `eval/m9bm/runs/lib_R/results.jsonl` (1.18 MB)
    - `eval/m9bm/sizes_N5/results.jsonl` (1.00 MB)
    - `eval/m9c/expect_R.jsonl` (1.11 MB)
    - `eval/m9c/runs/R/results.jsonl` (1.10 MB)
    - `eval/m9c/sizes_N5/results.jsonl` (1.62 MB)
    - `eval/m9c2/expect_R.jsonl` (1.23 MB)
    - `eval/m9c2/runs/R/results.jsonl` (1.15 MB)
    - `eval/m9c2/sizes_N5/results.jsonl` (1.96 MB)
- **The `report.py` files on `main`.** Each was run on a copy of the merged tree (the data absent); none wrote
  anything, and each exits with code 1. The milestone 9 ones already stopped before writing when their data was
  missing; their messages now name the tag: `m9a2` and `m9a3` said "on branch m9 (and on milestone 9's data tag)", now
  "on tag m9-data"; `m9a4`, `m9b`, `m9bm`, `m9a5`, `m9c`, `m9c2`, `m9b2` list the missing files and now add "(the
  data is on tag m9-data; see eval/README.md)". `Test/m9a1_check.py` fails reading `../m8-data/eval/m8a/rules.jsonl`
  (`FileNotFoundError`) before it writes. These message edits are on `main` only; the tag keeps the earlier text.
- `eval/README.md`: the kept files, the milestone 9 fixtures and why, the tag, and the commands that regenerate each
  report on it. `CLAUDE.md` for `main`: the layout and where the data lives, milestone 9 done and the defaults, the
  rule that tests set their options explicitly (already there since the defaults stage), the second test machine and
  its 24 GB ceiling (already there), the harness notes kept; the next step is milestone 10's plan.
- **The merged tree's `run_all`** (`eval/run_all_m9_merge.log`): exit status 0, started 8 December 2026 20:24, ended
  9 December 06:23, 598 min, on the merged index tree
  `bc60bda` before the commit (NOTES.md and the log itself were added after). No test needed a removed file, so no
  fixture was added beyond those listed above. Its 53 sections, 229 PASS lines and every pass/fail count equal
  `eval/m9end/run_all_end.log`'s (times aside); no FAIL line.

Regression: `Test/run_all.sh` (milestones 0 to 9b-2 and the defaults stage) exit status 0 on 9 December 2026, 598 min,
the merge of `m9-data` into `main` (`eval/run_all_m9_merge.log`).



## Milestone 10 (`M10_PLAN.md`)

Milestone 10 is the last (M10_PLAN 1). It runs on branch `m10`, made from `origin/main` at `52b457d` on 9 December 2026;
`M10_PLAN.md` (md5 `14547d0f745a3e001c4952e116279097`, checked) is at the root, committed as given.

### 10a: the features (M10_PLAN 2; 9 December 2026)

#### The machine (M10_PLAN 1)

The third computer, used only for computation. Recorded on 9 December 2026:

- `lscpu`: Intel Core i5-10400 @ 2.90 GHz (family 6, model 165, stepping 3, microcode 0xe0), 1 socket, 6 cores, 12
  threads, 800 MHz to 4.3 GHz; L1d 192 KiB, L1i 192 KiB, L2 1.5 MiB (6 instances), L3 12 MiB; AVX2.
- `free -h`: 31 GiB total, 28 GiB available at the start; **swap 0 B** (no swap device).
- `lsblk`: one disk `sda`, 232.9 GB, one partition mounted at `/` (229 GB, 45 GB free at the start of 10a, 80 % used).
- Kernel `Linux 7.3.6-arch1-2 #1 SMP PREEMPT_DYNAMIC` (Arch Linux), systemd 262, Python 3.14.10.
- Lean `4.36.0` (commit `611c117bfaf7`, Release), elan 4.2.4; the toolchain's CaDiCaL **2.1.2** (the one `findSolver`
  uses). A system `cadical` 3.1.0 is on `PATH` (`/usr/bin/cadical`): it is not used, since `findSolver` takes the
  toolchain's before `PATH`.
- The user session has the memory controller delegated (`cpu memory pids`). `vm.overcommit_memory` was 0: it is now 1,
  in `/etc/sysctl.d/99-overcommit.conf` (applied with `sysctl -p`). The driver's slices keep `MemorySwapMax=0`.
- The repository: the checkout already on this machine (branch `eval-m7`, three untracked milestone 7 logs) was used
  in place of a fresh clone: `git fetch`, then `m10` from `origin/main`. **Deviation (step 1):** the plan says clone; the
  existing checkout is the same repository with the same remote, and nothing in it was changed. `M10_PLAN.md` was in
  `~/Downloads`, not at the root of the working tree: it was copied to the root and its md5 checked before the commit.
  Pushing works from this machine with the credentials already set up.
- The full build (`lake build` of every target of `run_all.sh`, the libraries and `Test.MathBench`): 135 jobs, about
  8 minutes.

#### Step 3: the pins (M10_PLAN 2.1, "Pinning first")

- **What relied on N = 8:** every call of `solve_by_sat` without `(nodes := N)` in the tests, scripts and harness. The
  search (`solve_by_sat\s*\[` over `Test/`, `eval/`, `SolveBySat/`, `reference/`, in `.lean`, `.sh` and `.py`, plus every
  `evalTactic` and `solveCore` caller) found **12 calls, all in `Test/M9Lean.lean`** (lines 118, 158, 164, 170, 176,
  182, 188, 438, 444, 450, 456, 462: the iffEq and rewrite guards of 9a-1 and 9a-2). Each now gives `(nodes := 8)`
  (`f9a9aa1`). Nothing else relied on the default: the harness (`eval_run`) has its own N loop; `solve_by_sat_probe`
  (`Test/M8Rules.lean`) and `Test/M7Lean.lean`'s `solveCore` calls give N; the Python drivers do not call the tactic;
  the other matches are messages or documentation.
- **The check:** `run_all.sh` on `f9a9aa1` (the pins, nothing else changed), detached by `Test/m10_runall.sh`, log
  `eval/m10/run_all_pinned.log`; compared with `eval/run_all_m9_merge.log` by `Test/m10_logcmp.py`, which normalizes
  times, source positions, temporary paths and the build's job count, as the defaults stage did.
  **Result: exit status 0** (started 07:59:41, ended 11:29:56, 210 min; tree `f9a9aa1`); no FAIL line; 842 lines
  against 842, **0 normalized differences**, so the same results as the merge log. The positions in
  `Test/M9Lean.lean` did not move (the 12 lines were edited in place). The run took 210 min here against 598 on the
  milestone 9 machine.

#### Step 4: what Lean 4.36 can do while a tactic runs (M10_PLAN 2.3, 2.4)

Evidence: `eval/m10/probe/` (`lsp_probe.py` drives `lake env lean --server` over LSP and timestamps every
`publishDiagnostics` and, with `--watch-solvers`, the solver processes under the server; `probe_runs.log` holds the four
runs below; `LiveProbe.lean` is the experiment's tactics, which were built as a temporary library `Scratch`, removed
since).

1. **Messages while the tactic runs: possible, in the editor.** The sources (`Lean/Elab/Tactic/BuiltinTactic.lean`,
   `evalSepTactics`; `Lean/Language/Lean.lean`, `doElab`): a tactic's `logInfo` goes to the command's message log,
   which is reported when the command ends; `Core.logSnapshotTask` tasks are added to the snapshot tree only after the
   command too (`reportPromise` in `doElab`), so neither helps. But the tactic framework gives each tactic an
   incremental snapshot: when the tactic is marked `incremental` (`@[tactic …, incremental]`), `evalTactic` leaves
   `Term.Context.tacSnap?` set, and the tactic may resolve its promise `snap.new` itself. The language server reports
   every snapshot of the tree as soon as its task resolves. So the tactic resolves its snapshot with a node whose
   `finished` task holds a chain of `SnapshotTree` promises, and resolves one promise per line, with the line as the
   node's diagnostics. **Experiment** (`live_probe 5 1500`, five lines 1.5 s apart, then `logInfo`; run 1 of
   `probe_runs.log`): the client got the lines at 0.66, 2.16, 3.66, 5.16 and 6.67 s, and the final message at 8.16 s.
   **The tactic itself** (run 3: N search on `a = b ∨ a < b ∨ b < a` with `byCases`, time limit 30 s): the lines
   "N = 1 …", "N = 2 …", "N = 3 …" arrived at 0.97, 3.26 and 16.02 s, the error with the summary at 30.70 s.
   - Limits: the lines are snapshot diagnostics, so they stay in the editor after the call (as information messages at
     the tactic); `#guard_msgs` does not see them (they are not in the message log). Under a tactic that is not
     incremental (`first`, `<;>`, `try`…) `tacSnap?` is unset, and on the command line `internal.cmdlineSnapshots`
     makes `snap?` unset: there the lines go to the standard error stream (the fallback of 2.3), which `lake build` and
     `lake env lean` show as they come. Nothing in 4.36's "progress" notifications (`$/lean/fileProgress`) carries text:
     it gives ranges only.
2. **How a tactic learns of cancellation.** The language server sets the command's `IO.CancelToken`
   (`Core.Context.cancelTk?`) when an edit makes the elaboration stale. `Core.checkInterrupted` (called by `checkSystem`
   and by `withIncRecDepth`, so by `whnf`, `isDefEq`, `inferType`…) throws the interrupt exception when it is set;
   `try … catch` and `tryCatchRuntimeEx` in `CoreM` never catch it. `IO.checkCanceled` is for `Task` cancellation
   (`IO.cancel`), which the elaborator does not use for this. `CancelToken.onSet` registers a callback that runs when the
   token is set. Pure code (the encoder, `CNF.toDimacs`) checks nothing. **How often:** the token is a plain `Bool`
   (`isSet` is cheap); the call polls it every 1 to 50 ms while it waits for the solver or for the encoding task, and
   checks it between N, so it stops within 50 ms plus the time to kill the solver. **Experiment** (run 2, `cancel_probe`
   in a tactic, an edit at 3 s): `onSet` killed the child at about the time of the edit (the probe's clock and the client's are
   not the same, so no finer figure is claimed), and the polling saw the token 20 ms after `onSet` ran; the next
   elaboration started at once.
3. **How to stop a child process.** `IO.Process.Child.kill` (SIGTERM; with `SpawnArgs.setsid`, the whole process
   group), `Child.tryWait` (non-blocking), `Child.wait`. CaDiCaL exits on SIGTERM. `runSolverWith` sends SIGTERM, waits
   up to 1 s, then `kill -KILL`, and reaps the child, so no zombie and no orphan is left. **Experiment** (run 4, the
   tactic with a solver that waits 30 s, an edit at 3 s): the solver under the server was gone by 3.12 s (polled every
   0.1 s); the re-elaboration started its own solver, which was gone too once the server was killed at the end.

**Conclusion:** live editor lines are possible in 4.36 and are what 2.3 implements first; the standard error stream is
the fallback where there is no snapshot.

#### Step 5: the features

They act around the encoder (`SolveBySat/Tactic.lean`, and `SolveBySat/Solver.lean`'s `runSolverWith`); the compiler,
the forest, the encoder, the CNF and the decoder are unchanged (`git diff 52b457d -- SolveBySat/` touches only
`Tactic.lean` and `Solver.lean`). `solveCore` (used by `Test/M7Lean.lean`) is kept as it was.

- **The driver.** `runPhase` compiles once, computes s(root) when R1 is on, then for each N: the time and
  cancellation checks, the encoding, the checks after it (cancellation; in the N search also the heartbeat limit: see
  "The heartbeat regression" below), a feedback line, `runSolverWith` with the deadline and the token,
  then the decoding (as milestone 9: the model check, `verbose`, `outcomeLog`). `evalCall` runs one call or the two
  phases of `solve_by_sat!`, gives the messages and the suggestions. Both tactics are `@[tactic …, incremental]`
  elaborators over one argument syntax `solveBySatArgs`; the arguments are, in order, `[H] (nodes) (maxNodes)
  (timeout) (classical)` and milestone 9's.
- **The new options**, each in the docstring with its default: `maxNodes` (10), `timeout` (60, provisional), `classical`
  (false), `feedback` (true), `suggest` (true). **Deviation:** `feedback` is not in the plan. It is needed so that the
  Lean test files written before milestone 10 keep their messages (the summary has times; the lines would go to the
  standard error stream of every test): they pin it off. It turns off both the lines and the summary.
- **The pins of the new options:** every Lean test file of milestones 2 to 9 (the 14 with a pin block, and
  `Test/M9Defaults.lean`, which pins only these) pins `maxNodes` 10, `timeout` 0, `classical` false, `feedback` false,
  `suggest` false: the behaviour they were written for. `pin_option` now also takes a number (`Test/Pin.lean`).
- **Testing support:** `lastSolverPid`, `lastSuggestions`, `lastExactInfo` (IO refs the tests read);
  `Test/M10Util.lean` (`#norm_msgs`: times replaced by `_ s`; `#stderr_msgs`; `snap_lines`: a tactic run with an
  incremental snapshot as the server gives one; `catchAll`; `phpCNF`; the `#reelab` tally); `Test/m10_slow_solver.py`,
  a solver for `SOLVE_BY_SAT_SOLVER` that never answers a CNF of more than `SOLVE_BY_SAT_SLOW_ABOVE` clauses and runs
  CaDiCaL on the others, so that where a time limit stops a call does not depend on the machine's speed.

1. **N search (2.1)**, `Test/M10Search.lean` (14 guards): the least N (3, with N = 1, 2 answered UNSAT); `(nodes := 4)`
   finds the proof and says it is not minimised; `(nodes := 2)` and `(nodes := 0)` give milestone 9's message;
   `maxNodes` as argument and option ("no proof with at most 2 nodes exists in the class"); the search starting at
   s(root) = 5 ("N < 5: no proof (node bounds …)"); s(root) > `maxNodes`: no N tried; without R1 the search starts at 1;
   s(root) = ∞ (`False`, `∀ P : Prop, P`): the search ends at once, with `verbose`'s early-exit line; `feedback` off gives
   milestone 9's messages exactly. **The three messages:** "no proof with at most k nodes exists in the class" (k =
   `maxNodes`); "no proof with at most k nodes; stopped at N = k + 1 after T s" (2.2); "the proof is not certified
   minimal: a smaller N hit a limit". **Deviation (observation):** the third cannot happen with the plan's time limit:
   the solver gets all the time left, so a limit at some N ends the call, and no larger N is tried after it. The
   summary keeps the line for the case, which no test reaches. Note: R1's bound is conservative (8b): for
   `(h : P) : Q` s(root) is 1, so the search tries every N up to `maxNodes`; only goals no clause can match have
   s(root) = ∞.
2. **The time limit (2.2)**, `Test/M10Timeout.lean` (6 guards, with the test solver): stopped at N = 5 after the bounds
   (`timeout` as option and argument); N = 1 to 3 answered, stopped at N = 4; with `(nodes := 5)` ("stopped at N = 5
   after T s, before the solver answered"); 0 means none; `solve_by_sat!` gives each phase the full limit; no solver is
   left after a stop. The messages say how to allow more time.
   - **The encoding.** With the tactic interpreted (below), the encoder is slow: 12 s for 504k clauses at N = 3 of
     `a = b ∨ a < b ∨ b < a` with `byCases`, against 1.3 s for CaDiCaL to answer it. Pure code cannot be stopped, so
     with a time limit, or under the language server, the encoding (and the DIMACS text) runs as a dedicated task that
     the call stops waiting for at the deadline or on cancellation (`encodeTask`; the task then finishes in the
     background and its result is dropped). Its heartbeats are added to the call's (`IO.addHeartbeats`; heartbeats
     are counted per thread), so `maxHeartbeats` still covers it. On the command line with no time limit (every test
     written before milestone 10, which pins `timeout` 0), the encoding runs inline as in milestone 9. Before this,
     a 15 s limit stopped the call after 17.15 s; with it, after 15.04 s.
3. **Feedback (2.3)**, `Test/M10Feedback.lean` (5 guards): the lines on the standard error stream and the summary in the
   info message; with a snapshot (`snap_lines`), the lines in the snapshot and nothing on the standard error stream; on
   failure, the summary in the error; `solve_by_sat!`'s phase lines; `feedback` off, nothing. The line per N is
   "solve_by_sat: N = 4: 1.0k variables, 12.0k clauses, solving…". The summary: the mode and limit, the compile time
   and forest size, the bounds, each N with its CNF size, time and answer, minimality, "classical: … may depend on
   `Classical.choice`" when `byCases` or `byContra` is on, and the total.
4. **Cancellation (2.4)**, `Test/M10Cancel.lean` (3 guards): `runSolverWith` on the pigeonhole CNF PHP(10) (11
   pigeons, 10 holes, 561 clauses; CaDiCaL takes 36.3 s on this machine) with the token set after 1 s: cancelled,
   ended within 1 s of the token, the solver's process gone; the tactic with its solver running (the test solver, the
   token 0.3 s after the solver started): Lean's interrupt within 1 s, the solver gone; the tactic in its encoding (24 s
   of encoding at N = 5 with `byCases` and `byContra`, the token after 1 s): interrupted within 1 s, no solver started.
5. **The heartbeat message (2.5)**, `Test/M10Heartbeats.lean` (6 guards): "solve_by_sat: ran out of heartbeats at N = 2,
   while encoding; the largest CNF so far has 1.8k variables and 5.9k clauses (N = 1)." then the limit, how to raise
   it, and that a smaller H, a smaller N or fewer options reduce the cost; while compiling ("no CNF was built yet");
   with a time limit (the encoding task's heartbeats counted); with `(nodes := N)`, the limit reached while compiling,
   and the milestone 9 answer where the limit is passed only in the encoding (below); `solve_by_sat!` does not try
   phase 2 after it. The stages are compiling, encoding, solving (reading the model) and decoding; the solver's own time is
   not heartbeats.
6. **`solve_by_sat!` (2.6)**, `Test/M10Bang.lean` (8 guards): phase 1 proves; phase 1 finds none and phase 2 does
   (Bool and Nat induction); its summary names the phase; `(induction := false)` in the call applies to phase 2; neither
   phase (each one's reason); `(nodes := N)` in both; `solve_by_sat` alone does not do phase 2. A phase that fails by an
   internal error or the heartbeat limit ends the call (the next phase would share the limit). Options set by
   `set_option` are not "given in the call": phase 2 turns its three on over them.
7. **`(classical := true)` (2.7)**, `Test/M10Classical.lean` (7 guards): ¬¬A → A has no proof up to 5 without it, and a
   proof with it (`#print axioms`: `propext, Classical.choice, Quot.sound`); `p ∨ ¬p`; the option `solve_by_sat.classical`;
   the call's own `(byCases := false) (byContra := false)` win; the summary's line; in `solve_by_sat!`; the defaults'
   proof of `P ∧ Q` depends on no axiom.
8. **"Try this" (2.8)**, `Test/M10TryThis.lean`: the message ("Try these:" with the pinned call and `exact …`, then the
   summary when `feedback` is on); unused constants left out of the pinned call (checked first); an option the proof
   used kept (`induction`), one it did not left out (`byContra`); `solve_by_sat!`'s phase 2 gives a `solve_by_sat` call
   with the options it needed; `suggest` off gives nothing.
   - **The pinned call:** the constants of H the proof term uses, `(nodes := k)`, and the options that differ from
     those in scope (what a pasted call gets): the ones the call turned off, and the ones it turned on when the proof
     uses what they add (a rule clause for the rewriting options, an induction clause, an elimination clause,
     `Classical.em`, `Classical.byContradiction`; `iffEq` and proof fields are kept when on). When it has fewer
     constants or options than the call, it is run first, at k, on its own thread (`Core.wrapAsync`, so its heartbeats
     do not count against the declaration's); if it finds no proof, the call's own constants and options are offered,
     whose CNF at k is the one solved.
   - **The exact term:** delaborated in the goal's context; its text, parsed again, must elaborate in the state before
     the call (`TryThis.isValidTactic`), with the default settings, then `pp.analyze`, then `pp.explicit`, each also
     under `expose_names`; if none works, it is left out and the reasons are recorded.
   - **The re-elaboration test** (`#reelab`, M10_PLAN 2.8): **54 goals**: 29 from the Lean tests of milestones 2 to 9
     (M2 5, M3 5, M5 4, M7 1, M9 7, M9c 2, M9c2 2, M9b2 3) and 25 from the benchmarks (MathBench 8, MathBench2 6,
     MathBench3 5, MathBench4 6), each with the options its milestone needed, without `(nodes := N)`, at a 20 s limit
     and `maxHeartbeats` 0. **Proved 54. Pinned calls that close their goal when pasted: 54 of 54. Exact terms offered
     54, all with the default pretty-printer settings (`pp.mvars false`, as core's `TryThis`), and 54 of 54 close
     their goal when pasted; none left out.** So no setting other than the default was needed on these goals, and the
     fallback to the full call was not taken. (The first run had 5 goals not proved: their calls lacked
     `(inductionProofFields := true)`, which this file's pin sets to false in scope; the calls were corrected.)

**Bugs found on the way.**
- **Messages lost before an error** (found by the old tests M2, M3 and M5Lean in the pre-check): the first driver caught
  a phase's error with `try … catch` in `TacticM`, which restores the state and so drops the messages logged before
  the error (`verbose`'s lines before a no-proof error). The catch is now in `MetaM` (`liftMetaM`), as milestone 9's
  call was. `Test/M10Search.lean`'s `verbose` guard had been filled from the wrong output; it was filled again.
- **The heartbeat regression** (found by the first end run, `eval/m10/run_all_10a_first.log`, exit status 0): in the
  `m9a2` Lean suite's liberal run, two calls of `Test/M9Lean.lean` with `(nodes := 8)` (lines 169 and 175) ran out of
  heartbeats while encoding, where the pin check answered "no proof with at most 8 nodes". Milestone 9's code used 241013
  thousand heartbeats on them (over the 200000 limit) but never checked the limit between the pure encoding and the
  solver; the new driver's `checkSystem` after the encoding did. Fix (`8021159`): with `(nodes := N)` the call checks
  only cancellation after the encoding and before the decoding, so it answers as in milestone 9; the N search (new)
  keeps the heartbeat check. `M10Heartbeats`' explicit-N case now states the milestone 9 answer, and a case with
  `(nodes := 3)` that reaches the limit while compiling keeps the message tested. The end run was then made again.

**Deviation: commits.** The prompt asks for one commit per feature. The eight features share one driver (`runPhase`,
`evalCall`), written together in one rewrite of the tactic's last section, so they were committed as one commit of the
code with their test files and the pins of the new options, not eight; each test file is one feature's.

**Finding for the owner: the tactic runs interpreted.** Under `lake env lean` and `lake build` of a file that uses it,
the tactic's code (from the `SolveBySat` library, which is not precompiled) runs in Lean's interpreter. Measured on the
N = 3 encoding above: 12.9 s interpreted against 0.2 s with `precompileModules = true` loaded through `lake lean`
(DIMACS text 1.15 s against 0.09 s): about 60 times. The evaluation harness (`eval_run`) is compiled, so milestone 9's
evaluation times are not those a user sees. As a consequence, under Lean's default `maxHeartbeats` (200000) the N search
reaches only about N = 7 on small goals (the encoder's allocations count as heartbeats), and some milestone 9 proofs at
N = 6 do not finish within the 60 s default. `precompileModules` is not adopted here: it changes no CNF, but it changes
heartbeat counts (and so possibly the outcome of heartbeat-bound tests), the build, and what a `require` of the package
compiles. It is for the owner to decide, before 10c measures the tactic "as users will run it" and before 10b documents
its costs.

**Other observations.**
- Lean 4.36's parser fails on a structure instance or update with a line break right after a field whose value ends in
  a name ending in `?` (`b? := none,` then a new line, or `findIdx? …` before a line break): "unexpected identifier;
  expected '}'". The code keeps such fields at the end of a line's structure, or on one line.
- `#guard_msgs`'s report in 4.36 is a diff (`-`/`+` lines).

#### Step 6: the end record

- **Off-switches:** every off-switch script in `run_all.sh` passes byte-identical (54 of 54 DIMACS files against
  `eval/m8b/dimacs_md5.txt`, and 20 or 40 of 20 or 40 against each milestone 9 stage's code). No CNF changed.
- **The end record:** `Test/run_all.sh` with the new tests (`Test/m10_runall.sh`, log `eval/m10/run_all_10a.log`):
  **exit status 0**, started 15:07:15, ended 18:39:03, 211 min, tree `8021159`; no FAIL line. Compared with the pin
  check (`eval/m10/run_all_pinned.log`) by `Test/m10_logcmp.py`, with bare positions (`M2.lean:118`, the Lean suites'
  classification lines) also normalized: nothing removed or changed, 50 lines added (the eight M10 sections, at the
  end); the positions in the files with the new pin block moved by +7 lines. The M10 sections' feedback lines
  ("N = 1: … solving…") are the standard error stream of the tests' calls with `feedback` on.

**Regression:** `Test/run_all.sh` (milestones 0 to 9 and 10a) exit status 0 on 9 December 2026, 211 min, tree `8021159`
(`eval/m10/run_all_10a.log`).


### 10a-2: precompiling (M10_PLAN 7.1; 9 December 2026)

The owner's decision after 10a (amendment 7.1): the library is precompiled. `M10_PLAN.md` was amended as given (md5
`98d91cb5f57df89eca032d199463c096`, checked; `93bf530`). Evidence and tools are in `eval/m10/precompile/`.

#### Step 1: the lakefile

`lakefile.toml`, the `SolveBySat` library: `precompileModules = true` (Lake 5.0.0, the TOML key of `LeanLibConfig`).
Nothing else changed. Lake now builds, for each module of the library, its C file, object file and a shared library
(`.lake/build/lib/lean/SolveBySat_SolveBySat_*.so`), and the library's own `.lake/build/lib/libSolveBySat_SolveBySat.so`
(5.4 MB). The full build of `run_all.sh`'s targets: 130 jobs (120 before).

#### Step 2: no CNF changed

Every off-switch script passes byte-identical (`eval/m10/precompile/offswitch.log`: 54 of 54 against
`eval/m8b/dimacs_md5.txt`, three times, and each milestone 9 stage's 20 or 40). These scripts use the compiled harness,
which precompiling does not touch; the tactic's own CNFs were compared too, interpreted against compiled (step 4): the
DIMACS text has the same hash on all 96 CNFs encoded both ways.

#### Step 3: where the tactic runs compiled

`eval/m10/precompile/ModeCheck.lean` prints the `SolveBySat` shared libraries mapped in the process
(`/proc/self/maps`) and runs `a = b ∨ a < b ∨ b < a` with `byCases` at N = 3 (504k clauses), whose encoding takes
12.7 s interpreted and 0.26 s compiled.

| How the user runs it | Compiled? | Evidence |
|---|---|---|
| the editor: `lake serve` | **yes** | the probe (`lsp_probe.py --serve`, new flag): the library mapped, N = 3 in 0.55 s; the live line arrives before the result (`editor.log`) |
| the editor: `lean --server` under `lake env` | **yes** | the same (its file workers ask Lake for the plugins: `lake setup-file`) |
| `lake build` of a module that imports the package | **yes** | Lake passes `libSolveBySat_SolveBySat.so` as a plugin in the module's setup file (`Test.M2.setup.json`, `modes.log`); timed in the downstream project (step 6): N = 7, 10.5M clauses, in 15 s |
| `lake lean FILE` | **yes** | the library mapped, N = 3 in 0.48 s (`modes.log`) |
| `lake env lean FILE` | **no** | nothing mapped, N = 3 in 12.67 s: `lake env` sets the search paths only; plain `lean` loads no shared library |
| `lake env lean --plugin=….so FILE` (or `--load-dynlib`) | yes | the library mapped, N = 3 in 0.48 s |

So a user runs the tactic compiled everywhere except under a bare `lake env lean`. **`Test/run_all.sh` runs every Lean
test that way, so its tests still run interpreted** (step 7).

#### Step 4: the measurement

`eval/m10/precompile/Measure.lean` (`sbs_measure`): 10 goals, 5 from the Lean tests (`M2 le_trans`, `M9 not_le`,
`M9 rewrite_trans`, `M9Lean`'s `m9b_nested`, the goal of `M10Heartbeats`) and 5 from the benchmarks (one per
benchmark, two from the first), each with the options it needed and milestone 9's defaults. Each is compiled as the
call compiles it, then for N = 1 to 10 encoded with its DIMACS text inline as the call does (time; heartbeats in
thousands, the unit of `maxHeartbeats`; the hash of the text), then solved by CaDiCaL with a 60 s limit. An encoding over
120 s ends the goal's larger N. Interpreted: `lake env lean`; compiled: `lake lean`; both in a 24 GB slice.
`eval/m10/precompile/MEASURE.md` (written by `report.py`) has every N.

| goal | proof at N | N = 10 enc. ms interp. / comp. | N = 10 hb interp. / comp. | reach (200000 hb) interp. / comp. | reach (60 s) interp. / comp. |
|---|---|---|---|---|---|
| M2 le_trans | 5 | 1809 / 36 | 25128 / 654 | 10 / 10 | 10 / 10 |
| M9 not_le | 1 | 15163 / 307 | 210617 / 5668 | 6 / 10 | 10 / 10 |
| M9 rewrite_trans | 4 | 18716 / 384 | 257398 / 6711 | 6 / 10 | 9 / 10 |
| M9 m9b_nested | 9 | 13159 / 107 | 74175 / 1864 | 9 / 10 | 10 / 10 |
| M10Heartbeats trichotomy | 7 | — / 14693 | — / 270704 | 2 / 6 | 4 / 7 |
| bench order_le_or_lt | 5 | 7752 / 156 | 107803 / 2899 | 8 / 10 | 10 / 10 |
| bench set_nonempty_mono | 4 | 10459 / 215 | 149276 / 3934 | 7 / 10 | 10 / 10 |
| bench2 gen_shift | 4 | 6949 / 142 | 95263 / 2575 | 8 / 10 | 10 / 10 |
| bench3 strong_basic | 4 | 4542 / 94 | 64761 / 1673 | 9 / 10 | 10 / 10 |
| bench4 split_basic | 6 | 1522 / 31 | 21950 / 542 | 10 / 10 | 10 / 10 |

DIMACS text the same interpreted and compiled on all 96 CNFs encoded both ways; per-N tables in `eval/m10/precompile/MEASURE.md`.

The encoding is **about 49 times faster** compiled (the median over the 70 CNFs of more than 10k clauses encoded both
ways; 43 to 123 times) and uses **about 37 times fewer heartbeats** (the median over all 96; 13 to 40 times: the
interpreter allocates more). The reach is the largest N the N search gets to from N = 1, when no
proof stops it first: the call's heartbeats (compile and the encodings of N = 1 to k) within 200000, and its time
(compile, the encodings and CaDiCaL) within 60 s. The goals' least proofs are at N = 1 to 9.

- **Interpreted**, the default `maxHeartbeats` ends the search at N = 6 to 10 on the other nine goals (N = 6 on
  three), and at N = 2 on the `byCases` goal; the 60 s limit at N = 9 to 10 on the nine, at N = 4 on the `byCases`
  goal.
- **Compiled**, 9 of the 10 goals reach N = 10 within both defaults. The `byCases` goal reaches N = 6 by heartbeats,
  N = 7 by time.
- **The real call under every default** (`Defaults.lean`, `defaults.log`), on the `byCases` goal, whose least proof has
  7 nodes: compiled, it runs out of heartbeats at N = 7 while encoding (N = 1 to 6 answered UNSAT); with
  `maxHeartbeats 0` the same call finds the minimal proof at N = 7 in 27 s, within the 60 s limit. Interpreted, it runs
  out of heartbeats at N = 3; with `maxHeartbeats 0` the time limit stops it at N = 5.
- **10a's 54 re-elaboration goals under the defaults** (`Reelab54.lean`, made from `Test/M10TryThis.lean` by
  `make_reelab54.py` with the time limit 60 s and Lean's default `maxHeartbeats`): **54 of 54 proved in both modes**,
  every suggestion closes its goal; 7 s in all compiled (slowest goal 0.28 s), 39 s interpreted (slowest 3.1 s).

#### Step 5: the heartbeats (a finding for the owner)

The N search still cannot reach N = 10 under the default `maxHeartbeats` on every goal: compiled, the `byCases` goal
stops at N = 7, where its proof is. Its encodings of N = 1 to 7 cost 102 + 879 + 4809 + 14907 + 33276 + 58834 + 96333 =
209140 thousand heartbeats, over 200000, though they take 11.2 s of the 60 s. The heartbeats grow with the CNF (about 9
per clause compiled: 270704 thousand for 29.9M clauses at N = 10), so on any goal with large CNFs the heartbeat limit,
not the time limit, ends the search, and a proof the time limit allows is lost.

**Proposal: bound the encoding by the time limit only, when there is one.** The encoder is pure and terminates; with a
time limit (the default, 60 s) the call stops waiting for it at the deadline and on cancellation (10a, `encodeTask`), so
`maxHeartbeats` adds no protection there, only a second, lower bound in different units. Concretely: with `timeout`
> 0, the encoding's heartbeats would not be added to the call's (`encodeTask` would not call `IO.addHeartbeats`);
everything else (compiling, decoding, the elaborator's own work) keeps counting. With `timeout = 0`, nothing else bounds
the encoding, so its heartbeats keep counting, as now. The cost: a heartbeat-limited call is deterministic across
machines and a time-limited one is not; but the N search under a time limit is already machine-dependent. The other
choice, keeping the count, would need the documentation (10b) to tell users to raise `maxHeartbeats` for large goals.
Not changed here: the owner decides.

#### Step 6: a downstream project

Two fresh Lake projects outside the repository (`/home/tom/sbs-downstream-path` and `…-git`, deleted afterwards), each
with `lean-toolchain` 4.36.0, a library `Downstream` whose root is `eval/m10/precompile/Downstream.lean`, and the
package required as `path = "/home/tom/SolveBySAT"` or as `git = "https://github.com/LucasAllen1701/SolveBySAT.git"`,
`rev = "m10"` (at `616bc9a`). `lake build` (logs `downstream_path.log`, `downstream_git.log`):

- **The proofs:** the three quick-start goals of SPEC 2.3 (a chain of lemmas with `Nat.le_trans`, 5 nodes; the
  implication chain, 3; `A ∨ B → B ∨ A` by case analysis), by the N search with every default; `#print axioms`: none.
- **Compiled:** `libSolveBySat_SolveBySat.so` is mapped in the build's `lean`, and `a = b ∨ a < b ∨ b < a` with `byCases`
  at N = 7 (10.5M clauses) is proved in 14.5 s (path) and 14.6 to 17.9 s (git); interpreted, its encoding alone would take
  several minutes (155 s at N = 6).
- **Build time** (git, from an empty `.lake`: clone, the library's build with its C compilation, the file): 70 s, of
  which the N = 7 proof is 15 s; the path dependency reuses the repository's build: 15 s. 45 jobs.
- **Disk:** the dependency takes 77 MB (`.lake/packages/SolveBySat`): its build 70 MB (49 MB of it `lib`, with the
  5.4 MB shared library and the per-module ones), the sources 5.6 MB, `.git` 1.7 MB. The project's own build: 64 kB.

(The first version of the file also ran the N = 3 timing call, which has no proof, so `lake build` failed with that
error by design; it was replaced by the N = 7 call, which proves.)

#### Step 7: the tests

- **`run_all` runs the Lean tests interpreted** (`lake env lean`, step 3), so no heartbeat count in it changed, and
  nothing in it had to. To see what precompiling changes for the tests, `eval/m10/precompile/compiled_pass.sh` runs every
  Lean test file `run_all` runs directly, as it runs them, with `--plugin` (the Lean suites with `-D` flags are not
  repeated): every file passes except two.
  - **`Test/M10Cancel.lean`, the cancellation during the encoding:** compiled, N = 5's encoding (with `byCases` and
    `byContra`) ended before the token was set at 1 s, so the solver had started: the case relied on the interpreter's
    slowness. **Changed:** N = 6 (1.6M clauses; about 1.2 s compiled, a minute interpreted) and the token after 0.1 s;
    the expectation is the same ("no solver was started"), and it now holds both ways (`compiled_pass_before_cancel_fix.log`
    has the failure).
  - **`Test/M10Heartbeats.lean`:** compiled, each limit is reached later: the compile-stage case (300) runs out at N = 2
    while encoding, the encoding cases (20000) at N = 4 instead of N = 2, the explicit-N compile case answers no proof.
    **Not changed:** its guards hold where `run_all` runs it (interpreted), and every heartbeat message stays exercised
    there. A guard that holds in both modes is impossible for the encoding cases: to stop at N = 2, the limit must be
    between 3076 and 33179 thousand interpreted, and between 192 and 1071 compiled.
- **Proposal:** run `run_all`'s Lean tests compiled, as users run the tactic (`--plugin` on its `lake env lean` lines and
  in the Lean suites' scripts), with `M10Heartbeats`' limits lowered to compiled counts and the suites' heartbeat
  settings rechecked (800000 for 9c-2, 3200000 for 9b-2 were measured interpreted). Not done: it changes how every
  test runs, which is the owner's decision.
- **The end record:** `eval/m10/run_all_10a2.log`, exit status 0, 211 min, tree `6065b94` (the lakefile with `precompileModules`, M10Cancel's new case). Against `eval/m10/run_all_10a.log` (`Test/m10_logcmp.py`, plus bare `File.lean:N` positions normalized): 892 lines each, 0 differences. As expected, since `run_all` runs its Lean tests interpreted: no heartbeat count in it changed.

**Regression:** `Test/run_all.sh` (milestones 0 to 9, 10a and 10a-2) exit status 0 on 9 December 2026, 211 min, tree `6065b94` (`eval/m10/run_all_10a2.log`); the Lean test files compiled (`eval/m10/precompile/compiled_pass.sh`): every file passes except `Test/M10Heartbeats.lean`, whose limits are interpreted counts (exit status 1, `eval/m10/precompile/compiled_pass.log`).

### 10b: the user guide (M10_PLAN 3, amendment 7.2; 10 December 2026)

The two changes of amendment 7.2 (the owner's decisions on 10a-2's open points), then the guide.

#### Step 2: the heartbeats (7.2, decision 1)

- **The change** (`SolveBySat/Tactic.lean`, `encodeTask`): the encoding runs on its own thread, whose heartbeats were
  added to the calling thread's (`IO.addHeartbeats`). Now they are added only when the call has no time limit
  (`timeout = 0`); with one, the time limit and cancellation bound the encoding (pure and terminating). Nothing else
  counts differently: compiling, reading the model and decoding are on the calling thread, and `checkLimits` still runs
  after the encoding and after the solver in the N search.
- **The tests** (`Test/M10Heartbeats.lean`, compiled counts, windows found by probes on the trichotomy goal
  `a = b ∨ a < b ∨ b < a` with `[Nat.lt_or_lt_of_ne]`, `byCases`, `timeout = 0`: compiling runs out below about 75
  thousand, N = 1's encoding between 75 and 200, N = 2's between 200 and 1100):
  - compiling at 40; encoding at N = 2 at 500, with the pinned `timeout 0` and with an explicit `(timeout := 0)`;
    `solve_by_sat!` at 500 (encoding, N = 2); `(nodes := 3)` at 40 (compiling) and at 500 (no proof, as in milestone 9:
    with `(nodes := N)` the limit is not checked after the encoding);
  - solving: `(timeout := 300)` at 500 runs out at N = 7 "while solving" (reading the 1.3M-variable model counts);
  - decoding: `(nodes := 7) (timeout := 300)` at 5000 runs out "while decoding";
  - under every default (set explicitly in the case: `maxHeartbeats` 200000, `timeout` 60, `maxNodes` 10, `feedback`
    and `suggest` on, `classical` off): the goal is proved at N = 7, minimal, with the summary of N = 1 to 7 and "Try these" (the pinned call and
    the `exact` term); about 27 s.
- **Deviation:** 10a's case "with a time limit, the encoding's heartbeats are added" (it ran out while encoding with
  `(timeout := 300)`) tested the behaviour decision 1 removes; it now expects the new behaviour (the same call runs out
  while solving at N = 7). Its twin without a time limit keeps the old expectation. No test was dropped.

#### Step 3: the tests run compiled (7.2, decision 2)

- `Test/run_all.sh` and every Lean suite script (`m8c1_lean.sh`, `m9a1_lean.sh`, `m9a2_lean.sh`, `m9a4_lean.sh`,
  `m9b_lean.sh`, `m9c_lean.sh`, `m9c2_lean.sh`, `m9b2_lean.sh`, and also `m9end_lean.sh` and `m9c2_fixchecks.sh`, which
  `run_all` does not run) build `SolveBySat SolveBySat:shared` and run each Lean file with
  `lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so` (`SBS_PLUGIN`). `lake build SolveBySat` alone
  does not rebuild the shared library, so the target is named.
- `Test/M10Heartbeats.lean`'s limits are compiled counts (step 2).
- **The suites' heartbeat settings are kept:** 800000 (9c-2) and 3200000 (9b-2) were measured interpreted; compiled counts
  are about 37 times lower (`eval/m10/precompile/MEASURE.md`), so both still cover their calls, and the compiled run gives
  the same per-call results as the interpreted one (below), which a call running out would change.
- **The check:** `eval/m10/run_all_10b_compiled.log`, exit status 0, 87 min, tree `4b4bd21`. Against
  `eval/m10/run_all_10a2.log` (`Test/m10_logcmp.py`, bare positions normalized): 892 lines each, **0 differences**. The
  raw diff has 19 changed lines: 18 times (ms or s, within 3 %) and the name of `m9a2_lean.sh`'s temporary log directory.
  No difference from heartbeats: the guards of `M10Heartbeats` print nothing when they hold, and no Lean suite result
  changed.
- **Time, compiled against interpreted** (section times from a watcher on the log, 5 s resolution,
  `eval/m10/run_all_10b_compiled.sections`; the interpreted run had no watcher, so its split assumes the non-Lean
  sections took the same time, which the executables' own times confirm to within 2 %):

  | | interpreted (10a-2) | compiled (10b) |
  |---|---|---|
  | whole `run_all` | 211 min (12689 s) | 87 min (5266 s) |
  | executables, off-switches, stop checks, builds | about 76 min | 76 min (4569 s) |
  | Lean test files and the Lean suites | about 135 min | 12 min (700 s) |

  The Lean part runs about 11 times faster; what is left is the test executables (`test_m1` and `test_m5` with their
  three settings take 58 min).

#### Step 4: the user guide

- **`README.md`**, the sections of M10_PLAN 3 with 7.2's additions: what it is and is not (pointing to SPEC.md for the
  design); Installation (Lean 4.36.0, the `require` in `lakefile.toml` and `lakefile.lean`, the dependency's first
  build about a minute and 77 MB, **run it compiled**: the editor, `lake build`, `lake lean`; a bare `lake env lean`
  is interpreted, about 50 times slower; `SOLVE_BY_SAT_SOLVER`); Quick start (an example first, with its output); How
  a call runs (N search, **the time limit and the heartbeat limit, and which bounds what**, feedback, "Try this",
  cancellation, speed); The options (a table with defaults and costs); `solve_by_sat!` and classical proofs (with
  `#print axioms`); What it can prove (examples per option); What it cannot prove (a table); Tips; Troubleshooting (one
  entry per message the user can see). Plain words, examples before explanations.
- **Sources of the numbers:** the options' costs (clause ratios at N = 5: `rewrite` about 4.5, `rewriteMiddle` 3.9,
  `rewriteLiberal` 6.6, `cases` 1.07 and 1.6 on goals with ∨/∃ hypotheses, `induction` 1.9, `inductionUsing` 1.02,
  proof fields 1.01, `byCases` with `byContra` 3.5, from 148 thousand to 4.4 million clauses on the compounding goal),
  the defaults' measurement (0 lost, 4 gained, work up to 12.6 times), 9 lemmas at N = 12 is 4.2 million clauses and the
  estimated 13 % above 2.5 GB: SPEC 7.6 and M9_PLAN 6.15's measurement; the speeds (about half a second per million
  clauses to build, 10 million clauses built and solved in about 15 s, 50 times slower interpreted), the 77 MB and the
  minute: 10a-2's `eval/m10/precompile/MEASURE.md` and NOTES "10a-2", **all compiled**, and the guide says so (and names
  the machine). Every output shown is the output of the block above it, compiled.
- **The guide is tested.** `Test/Readme.lean` holds every ```` ```lean ```` block of the README (14, including the two
  indented ones in Tips), verbatim and in order, each after a `-- README.md:<line>` comment. A block marked
  `<!-- readme: output -->` or `<!-- readme: fails -->` in the README is followed there by a ```` ```text ```` block, and in
  `Test/Readme.lean` it is preceded by `#guard_msgs in #norm_msgs in` with exactly that message (times as `_ s`): 5 blocks
  (the quick start's output, two `#print axioms`, and the two failures, `2 + 2 = 4` with its whole summary and the
  rejected constant `Nat`). `Test/readme_check.py` checks all this (a changed block, a changed message, a reordering, a
  dropped mark and a guarded unmarked block each make it fail; tried on mutated copies), and `run_all.sh` runs it and
  then `Test/Readme.lean` compiled (its output, every call's feedback and suggestions under the defaults, is shown only
  on a failure; a changed guarded message makes the file fail, tried).
- **Deviations:**
  - `Test/Readme.lean` pins every option to its default except `inductionProofFields`: its default is "unset, follows
    `induction`", which `pin_option` cannot express, and the guide's `Fin n` example relies on it. The file therefore
    depends on that one default, which `Test/M9Defaults.lean` also tests.
  - The two `theorem` blocks (`not_not_elim`, `or_swap`) are compiled but not guarded: a theorem's messages come through
    an asynchronous snapshot, which `#norm_msgs` cannot normalize, and their feedback arrives as an extra message. The
    guide gives their suggestions in prose (taken from the compiled output) and guards the `#print axioms` that follow.
  - `rev = "main"` in the installation: the milestone 10 features reach `main` only at the merge (10e).
- **The docstrings** of `solve_by_sat` and `solve_by_sat!` agree with the guide: a paragraph on the two limits and one on
  running compiled (pointing to README.md); `timeout`'s row no longer says "provisional, set after the limits study"
  (the guide gives 60 s as the default; 10c's limits study may still change it, and both would then change);
  `rewriteSymbols`' row says what the symbols are. `solve_by_sat!`'s already agreed.

#### Step 5: the end record

`eval/m10/run_all_10b.log`: exit status 0, 87 min (5260 s), tree `6f033a6` (marked dirty: only this section and
CLAUDE.md were being edited, neither of which `run_all` reads). Against the compiled check (`run_all_10b_compiled.log`,
`Test/m10_logcmp.py`): 895 lines against 892, the only differences the three new lines of the README check; against
10a-2's interpreted record, as in step 3, none beyond times.

**Regression:** `Test/run_all.sh` (milestones 0 to 9, 10a, 10a-2 and 10b; its Lean tests compiled) exit status 0 on
10 December 2026, 87 min, tree `6f033a6` (`eval/m10/run_all_10b.log`), with the same results as 10a-2's interpreted
record (`eval/m10/run_all_10a2.log`) and the README check.

### 10c: the final evaluation (M10_PLAN 4, amendment 7.3; 10 December 2026)

#### Steps 1 to 3: the plan, the guide's corrections, the inputs

- `M10_PLAN.md` amended (7.3), md5 `7ba8aaba5d72ab0a4e199af7c03ae174` (`4335e62`). The four corrections of 7.3 to
  `README.md` (`d47970e`); `Test/readme_check.py` and `Test/Readme.lean` pass. `Test/Readme.lean`'s `-- README.md:<line>`
  comment of the last block moved up one line with the deleted sentence (a comment only).
- **The inputs** (`python3 Test/m10c_run.py setup`, from the tags, read with `git show`; `eval/m10/inputs_md5.txt`):

  | file | md5 | lines |
  | --- | --- | ---: |
  | `sample.tsv` | `d8d14e366d9b928b77f9dc0e4306f338` (7.3's) | 600 |
  | `sample_L2.txt` | `d1f935ec5e7b11132109f7626dfc5396` (7.3's) | 50 |
  | `specs_final.jsonl` | `48aa242de88b98bc774cf8edcf358b0a` | 600 |
  | `specs_L1.jsonl` | `c1fc5b043cea45221124a7eaf75183ab` | 15 |
  | `specs_L2.jsonl` | `15538875583dfa8b518ffcef8335c143` | 50 |
  | `specs_check.jsonl` | `e8878e087e07f65ca3260196fbb072fa` | 40 |
  | `ref_check.jsonl` (9a-5's strict_B records) | `29db63ec941c6423c4df714f4c29f104` | 40 |

  - The population (`eval/final/results.jsonl` on `m7-data`, md5 checked): 3,000 keys `main:A/`, 3,000 `main:B/`. The
    sample's milestone 7 outcomes: 13 Tier A and 86 Tier B proved (as 7.3 says).
  - **The final specs** are milestone 7's (`eval/specs_full.jsonl` on `m7-data`): its H and tier. For the 108 sample
    goals that milestone 7 also reran (`eval/specs_rerun.jsonl`), the H is the same, and every sample goal's final record
    names the same H. **`baselines` is set false**: the baselines (library_search, solve_by_elim) are milestone 7's
    comparison, not 4.1's, and would spend the watchdog's time before the N loop.
  - **L1** (checked against the stages' results files on `m9-data`, with 9b-m's `mem_B_all` reruns replacing B_all's
    records): exactly 7.3's 15 goals; their specs are the stages' `specs_full.jsonl`, their settings the stages' flags
    (`enc_flags`): MathBench 9 in `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases`, MathBench2 3 with
    `induction`, MathBench4 3 with `byContra,byCases,induction`; MathBench3 none.
  - **L2**: 177 goals (176 timeouts, 1 crash) of 9a-5's strict_R, the first 50 by the ranking, all timeouts; 9a-5's
    specs and flags (`…,rewriteTrim,iffEq,rewrite,cases`).
  - The limits study's specs carry `nmax` 12, `solver_s` 300, `loop_s` 1800.
- **Harness additions** (the tactic, the encoder and the defaults are unchanged):
  - `Test/EvalRun.lean`: a spec's optional `solver_s` and `loop_s` (as `nmax` already was) replace milestone 7's 20 s and
    120 s for that goal; a record with other limits gets a `limits` field. Without them every record is as before
    (smoke test: the same goal with and without, the same outcome and N).
  - `Test/eval_driver.py`: the 10c stop rules (`m10_stop`, `SOLVE_BY_SAT_EVAL_M10`, exit 19): a decoder failure or an
    internal error in every part; `regr` (defaults against off, bang's second phase against defaults): at an N both
    answered, the reference SAT and this run UNSAT; `same` (the consistency check): at an N both answered, different
    answers. `m10-selftest`: 37 passed, 0 failed. The header records a spec's own limits.
  - `Test/m10c_run.py`: setup, the parts, pilot, projection, check, status, publish.
- **Disk:** 41 GB free (7.3: at least 15).

#### Step 4: the consistency check

- 9a-5's `strict_B` (`eval/m10/specs_check.jsonl`, 40 runs, its flags and limits) rerun here at a 10 GB cap
  (`eval/m10/runs/check/`, one shard, 380 s), the 10c stop rules in mode `same` against 9a-5's records: **0 stops**
  (`python3 Test/m10c_run.py check`: 40 records, 0 stops). Where both machines answered an N, the answers agree.
- Outcomes: here 32 proved, 5 no proof ≤ N max, 3 timeouts; 9a-5's 29, 4, 7. Every goal proved there is proved here;
  the 3 gained proofs and the gained "no proof" are timeouts there.
- **Speed ratio**: on the 29 goals proved by both, `total_ms` sums to 38.6 s here against 109.4 s there: this machine
  is **2.83× faster**.
- `Test/run_all.sh` runs `eval_driver.py m10-selftest` (the 10c stop rules).

#### Step 5: the runs

- **Pilot** (5 runs of each part, `eval/m10/pilot/PROJECTION.md`): no stop; projected 15.1 h for the rest, under 4.3's
  96 h, so the full run went ahead detached (`Test/m10c_run.py runs full --publish`, `eval/m10/full_driver.log`),
  committing and pushing `eval/m10` (with `STATUS.md`) after every shard. It took about 17.5 h against the 15.1 h
  projected; bang had 448 goals, not the 360 projected from the pilot's share. The drivers' wall times, pilot
  included: off 2.4 h, defaults 4.5 h, bang 6.5 h, L1 0.7 h, L2 6.7 h.
- **Every part complete, 0 stops**: 600 off, 600 defaults, 448 bang (the goals the defaults did not prove), 15 L1, 50 L2;
  `python3 Test/m10c_run.py check`: 1,753 records, 0 stops. The `git_commit` in each part's header differs only because
  the publish commits advanced `HEAD`; `eval_run` was not rebuilt after step 3.
- **The bang setting** runs as two driver runs: the defaults part, and the second phase (`PHASE2`) on the goals it did
  not prove, each with its own process and limits (7.3: "with its own N loop and limits"). The report's bang time is the
  sum of the two phases' `total_ms`.

#### Step 6: the report

- `eval/m10/report.py` writes `eval/m10/FINAL.md` from the data files alone, with a data guard (tested on the incomplete
  data: it lists the missing L2 goals and writes nothing). It regenerates byte-identically twice and under
  `PYTHONHASHSEED` 3 and 91.
- **Added input**: `Test/m10c_run.py refs` writes `eval/m10/ref_L1.jsonl` (`7cb5fd4d…`), `ref_L2.jsonl` (`569fddfa…`) and
  `ref_m7.jsonl` (`eb7329fa…`): each study goal's record in its stage and milestone 7's record of each sample goal,
  trimmed, from tags `m9-data` and `m7-data`, so that the report needs no tag. (They and `report.py` were first committed
  by a publish commit of the run, `d9a678b`.)
- **A measurement fact**: in the final parts a shard of 50 goals runs in one `eval_run` process, and `hwm_mb` is that
  process's high-water mark, which accumulates over the shard (e.g. 731 MB to 10,345 MB in shard 0 of off). The report
  therefore takes a final run's memory as the larger of `rss_mb` (the process at the goal's end) and the solver's peak,
  and an out-of-memory crash at 24 GB. In the study (one goal per shard) `peaks.jsonl` is the run's slice peak.
- **The results** (`eval/m10/FINAL.md`):
  - **Coverage** (sample of 300 per tier, N ≤ 10, milestone 7's limits): off A 13 (4.3%, 2.5–7.3%), B 87 (29.0%,
    24.2–34.4%); **defaults A 28 (9.3%, 6.5–13.2%), B 124 (41.3%, 35.9–47.0%)**; bang A 29 (9.7%), B 125 (41.7%).
    Milestone 7: 4.7% and 27.9% of the population, 13 and 86 of this sample.
  - **Transitions**: off → defaults 52 gained (51 from "no proof ≤ 10", 1 from a timeout), 0 lost, 0 at another N; 154 of
    off's "no proof ≤ 10" become timeouts with the defaults. The second phase proves 2 of the 448 (both "no proof ≤ 10"
    with the defaults), and turns 93 "no proof" answers into timeouts; 6 memory crashes. No N where a reference found a
    proof and the next setting answered none.
  - **Certified "no proof ≤ 10"**: off 405, defaults 200, bang 105.
  - **Time**: proofs' median 0.1 s in every setting, max 11.6 s (off), 37.8 s (defaults); 98% of the defaults' proofs within
    30 s, all within 60 s. All runs: 2.3 h off, 4.5 h defaults, 10.7 h bang.
  - **Memory**: median 0.9, 1.1, 1.6 GB; runs over 10 GB 2, 6, 33; 6 out-of-memory crashes (bang's second phase).
  - **Rules used** (defaults' 152 proofs): congr in 41, trans 8, subst 6, symm 6, refl 2, propext 10, Or.elim 1,
    False.elim 1; 99 use none of them.
  - **The limits study** (solver 300 s, loop 1,800 s, watchdog 3,600 s, N ≤ 12): L1 9 proved of 15, L2 6 of 50. Of the
    61 goals that ended at a limit in their stage, 34 limits were only impatience (14 proved at N ≤ 10, 20 answered "no
    proof" for every N ≤ 10); 22 still end at a time limit and 5 at the 24 GB cap. One L1 goal, "no proof ≤ 10" in its
    stage, is proved at N = 11 (`set_union_inter_distrib`).
  - **Time to proof** of the study's 15 proofs: 2 within 30 s (13.3%), 6 within 60 s (40.0%), 8 within 120 s (53.3%),
    12 within 300 s (80.0%); the longest 487.6 s.

#### Step 7: the end record

- `Test/m10_runall.sh eval/m10/run_all_10c.log` (compiled, 90 min): **exit status 0**, tree `53db00a` (dirty only by
  NOTES.md and `eval/m10/report.py`'s memory measure, which `run_all` does not read). Against 10b's record
  (`Test/m10_logcmp.py`): 6 normalized differences, all expected: the 9c-2 and 9b-2 self-tests have one case more each
  (40 and 42: their check that every stop code has a name now includes exit 19), and the new section "10c stop rules"
  (37 passed, 0 failed).

**Regression (10c):** `run_all` exit status 0 with its Lean tests compiled (`eval/m10/run_all_10c.log`); the 10c stop
rules' self-test (37 cases) in it; the tactic, the encoder and every default unchanged; 0 stops in 1,753 runs.

### 10c end: the time limit, and TESTING.md (M10_PLAN 7.4; 12 December 2026)

10c was accepted. The owner decided that the default `timeout` stays at 60 s, and is final (amendment 7.4).

- **M10_PLAN.md**: the status line and section 7.4, as given (md5 `6ab39e2284a3bc795e0f18d7019b02b9`).
- **README.md**: under the time limit message, one sentence: a longer limit also lets the SAT problem grow (some calls
  of the evaluation passed 20 GB after two to three minutes), so watch memory with `(timeout := 300)` or `0`. Nothing
  else changed. One `-- README.md:<line>` reference in `Test/Readme.lean` moved (381 to 383); only the comment changed.
- **"Provisional"**: the README does not call the default provisional, but the option's description in
  `SolveBySat/Tactic.lean` (`solve_by_sat.timeout`) still says "Provisional default 60, to be set after the limits study
  (M10_PLAN 4.2)". Reported to the owner, not edited (the prompt's rule); it is a one-line prose change in the code.
- **TESTING.md** (new, at the root): setting up a project on `rev = "m10"`, what to test, the form of a finding, the
  kinds Claude sorts them into, an empty Findings section.
- **The setup, checked** in a temporary directory on this machine: `lake +leanprover/lean4:v4.36.0 new tryit lib`, the
  README's `[[require]]` with `rev = "m10"` (origin's `m10` at `c72d944`; the commits since are prose only), `lake
  update SolveBySat` **19 s** (the clone), the first `lake build` **50 s** (exit 0, the shared library built), 89 MB in
  `.lake/packages/SolveBySat` (70 MB of it its `.lake`; the README says about 77 MB). `lake lean` on a file with a
  `solve_by_sat []` goal: the proof and "Try these". Two things seen on the way, neither a fault of the package: the
  default `lake new` template has an executable whose `Main.lean` uses the template's `hello`, so replacing
  `Basic.lean` breaks `lake build` (TESTING.md uses the `lib` template); and a bare `solve_by_sat` without `[…]` is a
  parse error ("expected '['"), although the call still runs by error recovery. The README always writes the list, so
  this is left for 10d.
- The tactic, the encoder and every default unchanged.

**Regression (10c end):** `python3 Test/readme_check.py` (14 Lean blocks, 5 with their messages, 0 failures) and
`Test/Readme.lean` compiled (`lake env lean --plugin=… Test/Readme.lean`, exit 0). No full `run_all`: only prose changed.

### 10d-fix: the first findings (M10_PLAN 7.5; 12 December 2026)

The owner's findings 1 and 2 (`TESTING.md`) and the items found before the testing; the decisions are amendment 7.5.
The plan was edited as given (md5 `f15e1d0e2d22125bde49a3bf72e58e08`, commit `ba23f18`). Everything below ran on the
milestone 10 machine (Intel Core i5-10400), on branch `m10`.

#### Step 2: reproduction and measurement, before any code change (tree `ba23f18`)

Files in `eval/m10/fix/`. The language-server probe `eval/m10/probe/lsp_probe.py` was extended (new flags only; the old
ones behave as before): `--steps` (scripted edits: replace a line, or insert one at the top, after a number of seconds,
after the K-th solver process under the server has exited since the previous step, or after a diagnostic containing a
text), `--sample-out` (every 0.5 s: the worker's CPU time from `/proc/<pid>/stat`, its resident memory, the number of
`cadical` processes), `--diag-out` (every `publishDiagnostics` as a JSON line). It now starts the server in its own
session and kills the whole group at the end. `eval/m10/fix/display.py` reads `--diag-out` per declaration.

**2.1 The owner's file** (`Owner.lean`: finding 1's file, with `myAddZero` by `solve_by_sat! [myZeroAdd, mySuccAdd]`,
and `myAddSucc`, `myAddComm` by `solve_by_sat! [myZeroAdd, mySuccAdd, myAddZero]`; `lake lean`, 132 s;
`owner_before.log`):

| declaration | result |
| --- | --- |
| `myAddZero` | proved in **phase 2** at N = 6 (phase 1: no proof up to N = 10); "Try these" with the pinned call and `exact rec … (fun a a_ih => (fun x y z h₁ h₂ => Eq.trans h₁ h₂) … ) x` |
| `myAddZero'` (finding 1) | proved at N = 4; **only the pinned call** offered |
| `myAddSucc` | **not proved**: phase 1 "stopped at N = 1 after 60.30 s", "compiled in 60.30 s"; phase 2 stopped by the time limit at N = 7 |
| `myAddComm` | **not proved**: the same (phase 1 "compiled in 60.30 s"; phase 2 at N = 7) |

As the prompt expected: `myAddZero` proved in phase 2, `myAddComm` not proved. **One thing not expected: phase 1 of
`myAddSucc` and `myAddComm` never encoded.** Their "compiled in 60.30 s" is time spent waiting: `compile` reads the
type of each constant of H with `getConstInfo` (`Compile.lean`, line 520), which in Lean 4.36 is
`Environment.find?`, documented as "blocks until the constant's info is fully available", that is, until the proof of
`myAddZero` (elaborated in parallel, by its own `solve_by_sat!`, about 60 s) is done. The time limit runs while the call
waits. `getConstVal` (`findConstVal?`) would give the type without waiting. This is not in 7.5's decisions: **reported
to the owner, not fixed** (see the end of this section). *Later*: fixed under 3.5 (decision 3.3), since the wait is a
stage that does not stop (an edit cannot end it): see step 3.5. The decoder also uses `getConstInfo` (`Decode.lean`, 197, 223).

**2.2 Finding 1** (`Finding1.lean`, `finding1_before.log`): with `| succ n =>` the proof is found and only the pinned
call is offered; `lastExactInfo` gives six attempts, each "does not parse (expected token)": `default`,
`default, expose_names`, `pp.analyze`, `pp.analyze, expose_names`, `pp.explicit`, `pp.explicit, expose_names`. With
`| succ n ih =>` the first attempt (`default`) is offered:
`exact (fun x y z h₁ h₂ => Eq.trans h₁ h₂) (myAdd n.succ zero) (myAdd n zero).succ n.succ (mySuccAdd n zero) ((fun a b h => congrArg (fun y => y.succ) h) (myAdd n zero) n ih)`.

**2.3 Abandoned encodings.** `myAddComm`'s call, with `myAddZero` proved by hand so that phase 1 encodes
(`EncTimes.lean`, `enc_times.log`; encode and DIMACS text timed separately, `lake lean`):

| N | phase 1 clauses | encode + DIMACS (ms) | phase 2 clauses | encode + DIMACS (ms) |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 2,198 | 1 + 1 | 2,387 | 1 + 0 |
| 2 | 19,375 | 7 + 4 | 40,477 | 16 + 7 |
| 3 | 71,606 | 26 + 12 | 150,511 | 54 + 25 |
| 4 | 152,608 | 54 + 26 | 334,013 | 122 + 60 |
| 5 | 298,348 | 106 + 51 | 634,444 | 228 + 108 |
| 6 | 468,698 | 166 + 80 | 1,063,099 | 378 + 185 |
| 7 | 685,767 | 240 + 117 | 1,573,360 | 556 + 284 |
| 8 | 953,887 | 332 + 166 | 2,206,790 | 777 + 386 |
| 9 | 1,277,392 | 443 + 218 | 3,092,104 | 1,078 + 543 |
| 10 | 1,726,383 | 598 + 300 | 4,033,146 | 1,402 + 723 |

On this call an encoding is short: at most 2.1 s (phase 2, N = 10), and the search reaches only N = 7 or 8 in 60 s.

The probe (`lake serve`, `probe/*.lean`: the hand-proved `myAddZero` and one call in `myAddComm`, line 25), sampled each
0.5 s (CSV and log per run in `eval/m10/fix/probe/`):

| run | the stop | worker CPU after it | worker memory | `cadical` after |
| --- | --- | --- | --- | --- |
| `edit_before`: the `solve_by_sat!` call replaced by `sorry` 0.05 s after phase 2's N = 6 solver exited (the N = 7 encoding running) | edit at 82.73 s | **+0.84 s** (3.47 → 4.31 s CPU, grows until 83.9 s) | 1.80 GB, 1.87 GB after | 0 |
| `edit14_before`: `(nodes := 14)` with phase 2's options, replaced by `sorry` 3 s after the open | edit at 3.00 s | **+2.6 s** (3.03 → 5.64 s, grows until 6.1 s) | peak 2.44 GB, then 1.66 GB | 0 |
| `limit_before`: `(nodes := 10) (timeout := 1)`, phase 2's options | time limit message at 1.74 s | **+1.0 s** (until 2.7 s) | peak 2.04 GB | 0 |
| `limit14_before`: `(nodes := 14) (timeout := 2)` | message at 2.74 s | **+2.9 s** (until 5.6 s) | peak 2.43 GB | 0 |

In each, the worker went on computing after the call had ended, for the rest of the encoding that was running, then went
idle; no `cadical` was left. Timing the edit by the feedback lines alone did not work (they appear after an encoding),
so the edit is timed by the solver's exit after the "N = 6" line of phase 2 (two first tries, counting solver exits from
the open, missed: the watcher, polling each 0.1 s, does not see the shortest solver runs).

**2.4 The display** (`Owner.lean` through the probe, `display_before.{log,jsonl,csv}`, per declaration by
`display.py`): the file opened; at 30 s an edit in `mySuccAdd` (`:= rfl` to `:= by rfl`), at 60 s back; at 150, 155,
160 and 165 s each call replaced by `sorry`. **No declaration showed a proof that its call's final state did not have,
and no proof was followed by an error.** Two things the user sees, both Lean's own:

1. **Messages appear in file order.** `myAddZero'`'s call found its proof at 0.84 s (its "N = 4 … solving…" line), but
   its "Try this" was published only at 120.32 s, when `myAddZero`'s call above it ended. Lean's server reports the
   snapshots of a file in order: a finished call's result waits for every declaration above it. Meanwhile its line
   shows the last feedback line, which looks stale. *Later (step 5): wrong.* After the fix `myAddZero'`'s proof is shown
   at 0.96 s, and in a separate file a proof below a declaration that takes 20 s is shown at 0.73 s
   (`eval/m10/fix/order/`). The delay came with the `getConstInfo` waits of 2.1 (the only change on that path); how
   the waits delayed the messages of a declaration above them was not established.
2. **An edit above restarts the calls below.** Each edit (at 30, 60, 150, 155, 160 s) restarted every call after it: the
   feedback lines start again from N = 1, and a proof already shown (`myAddZero'` at 120.32 s) is replaced by its
   running state until the call finds it again (150.26 s). A call restarted beside others shares the processor, so it
   can end at the time limit where it succeeded alone: that is a plausible "proof, then fails", but it did not happen in
   this replay.

After the last edit (165.0 s) the worker was idle within 0.4 s and no `cadical` was left: the encodings of this file are
short. Also seen: `myAddSucc` and `myAddComm` waited, in phase 1, for `myAddZero`'s proof (2.1), each time it was
restarted.

#### Step 3.4, before building it: how the encoder checks for cancellation

Written before the code (the prompt's order).

- **The monad.** The encoder's builder monads become generic in a base monad `m` with one operation,
  `MonadEncStop.stopIfAsked : m Unit`: `CnfT m := StateT CNF m`, `EncT m := StateT LabState (CnfT m)`, and `encode`'s
  object-building pass `StateT Struct m`. `CnfM` stays `CnfT Id` (`StateM CNF`, as before), with
  `stopIfAsked := pure ()`, so `encode` and every test that builds a CNF with `CnfM` (M0, M8Diag, the M9 diffs) are
  unchanged. The stoppable instance is `StopIO := ReaderT (BaseIO Bool) (EIO Unit)`: `stopIfAsked` runs the check it
  is given and, if it says stop, throws `()`. No impure code inside pure code: the check is an ordinary `BaseIO` action
  in an `EIO` monad, and the pure encoder is the same generic code run in `Id`, where the check is `pure ()`. Lean
  specializes a generic function for each instance it is called with (instance arguments are specialized by default,
  `Lean/Compiler/LCNF/SpecInfo.lean`), so the `Id` encoder compiles to what it was.
- **Where and how often it checks.** (1) In `addClause`, after a clause is counted, when the clause count is a multiple
  of 4,096; (2) in `newVar`, when the variable count is a multiple of 16,384; (3) at the start of each node `a` in the
  object-building pass (which adds no clauses), and at the start of each node of each clause family's outer loop
  (*not built*: (1) and (2) proved enough; step 5 measures the largest gap between two checks). (4)
  The DIMACS text (`CNF.toDimacsT`, the same loop as `toDimacs`) checks every 4,096 clauses. The check reads the task's
  cancellation flag (`IO.checkCanceled`), the call's token (`Core.Context.cancelTk?`) and the deadline
  (`IO.monoMsNow`). The encoder of `myAddComm`'s phase 2 adds about 3 million clauses per second, so a check comes at
  least every few milliseconds wherever clauses are added; step 3.7's test measures the stop, and NOTES records the
  largest gap seen between two checks.
- **Why the clauses and their order cannot change.** The check only reads the clock, the token and the flag; it does
  not touch the CNF, the labels or the counters, and the code between checks is the same code in the same order. When
  it does not stop, the result is the one `encode` gives; when it stops, the result is discarded (`throw ()`, no
  Encoding is returned). The off-switch scripts check the DIMACS texts byte for byte, and a new test checks that the
  stoppable encoder with a check that never stops gives `encode`'s DIMACS text on the M10 goals.
- **The call.** `encodeTask` runs the stoppable encoder on its dedicated task with that check; on cancellation or at the
  deadline it also cancels the task, then **waits for the task to end** (it ends at the next check) before it returns,
  so nothing it started is left running. A global count of running encodings (`encodingsRunning`), incremented when an
  encoding starts and decremented when it ends, normal or stopped, lets the tests check that `solve_by_sat!`'s phase 2
  starts only with no encoding running. The encodings made without a task (the command line without a time limit, the
  testing-only least-N loop of `outcomeLog`, `solveCore`) use the same stoppable encoder with the token as the check.

#### Step 3: the fixes (commits `3976543` to `e0bff24`)

Each fix is its own commit, with its regression test; every test file pins its options (`Test/Pin.lean`).

**3.1 The list is optional** (`3976543`, decision 1). `solveBySatArgs` begins with `(" [" ident,* "]")?`; left out, the
list is empty. The pinned call still prints `[…]`. Test: `Test/M10dFix.lean`, section 1 (`solve_by_sat` and
`solve_by_sat!`, bare and with an option, and `[]` written out).

**3.2 The timeout's description** (`6e20c6b`). `solve_by_sat.timeout` now reads "the time limit of the whole call in
seconds, default 60; the SAT solver gets the time left. 0 means no limit: then nothing bounds a call or its solver."
("Provisional" is gone: 7.4 made 60 final.) The README's "about 77 MB" is "about 89 MB" (the size of `.lake/packages/SolveBySat` after
the first build in a fresh project, measured in 10c's end check: NOTES, "Step 7: the end record").

**3.3 The `exact` suggestion** (`09f796e`, decision 2). `exactSuggestion` prints the term in the goal's context with
`withExposedNames` (the names `expose_names` gives inaccessible hypotheses, as core's `TryThis` does) and tries, for each
pretty-printer setting (default, `pp.analyze`, `pp.explicit`), `exact …` then `(expose_names; exact …)`; it tries the
term beta-reduced (`Core.betaReduce`) first and, when that changes the term, the term as it is after. The first text
that elaborates again to a term defeq to the proof is offered. When none does, the summary ends with "exact term left
out: its printed text did not elaborate again (…)" and the first reason. Tests in `Test/M10TryThis.lean` (each
suggestion pasted in place of the call and elaborated again, `#reelab_ctx`): **the owner's goal as written** (the
induction hypothesis without a name: offered `(expose_names; exact Eq.trans (mySuccAdd n zero) (congrArg (fun y => y.succ)
a_ih))`, which elaborates; before: only the pinned call), an inaccessible hypothesis from `intro` (`(expose_names; exact h
h_1)`), two from `cases` (`(expose_names; exact hq right)`), and the summary's line when the term is left out (the
user's `pp.proofs false` prints a proof argument as `⋯`). The test's re-elaboration of the owner's theorem needs
`Elab.async false` (otherwise the suggestions are read before the proof is elaborated) and restores the environment
between elaborations (the theorem is declared each time).

The 54 re-elaboration goals (`Test/M10TryThis.lean`, compiled): every one still offers an `exact` term that
elaborates again; **4 are now beta-reduced** (`beta, default`), **50 had nothing to reduce** (`default`), **0 needed the
fallback** to the unreduced term, and none needed `expose_names` (their hypotheses are named). Expected texts changed by
decision (old → new):

| test | old | new |
| --- | --- | --- |
| `M9 rewrite_add_zero` | `… ok; exact (default) ok` | `… ok; exact (beta, default) ok` |
| `M9 rewrite_trans` | `… ok; exact (default) ok` | `… ok; exact (beta, default) ok` |
| `M9 rewrite_subst` | `… ok; exact (default) ok` | `… ok; exact (beta, default) ok` |
| `bench order_le_of_eq_of_le` | `… ok; exact (default) ok` | `… ok; exact (beta, default) ok` |
| the tally | `pretty-printer settings of the exact terms offered: default 54` | `… default 50, beta, default 4` |

The README's and `Test/Readme.lean`'s texts did not change (none of their terms has a redex); `readme_check` and
`Test/Readme.lean` pass.

**3.4 The encoder stops** (`c2ade2e`, follow-up `e0bff24`; decision 3.2), as designed above, with these differences:

- The checks at the start of each family's outer loop were not built (see the design note).
- **Names.** The generic gadgets are `CNF.newVarT`, `addClauseT`, … (`CnfT m`); the old names (`CNF.addClause`, …) are
  again their `CnfM` versions. The first commit gave the generic versions the old names, which broke the build of the
  test executables (`Test/M8Diag.lean`'s `SimM` and others lift the gadgets from their own monads, where the base monad
  cannot be inferred); `e0bff24` restored the names. `encode` is `Id.run (encodeT …)`, `encodeStop` runs `encodeT` in
  `StopIO`.
- **Testing-only option** `solve_by_sat.stopMutant`: `encoder` (the stoppable encoder's check never stops), `wait` (the
  state before 10d-fix: `encodeTask` neither cancels nor waits for its task), `solverLimit` (3.6: no `-t`).
- `encodingsRunning` counts the encodings running (incremented and decremented in a `finally` in the task);
  `phaseStartEncodings` records it at the start of each phase of `solve_by_sat!`; `stageLog` records the stages
  (compiling, compiled, encoding, solving, decoding, pinned, exact, done) for the tests.
- Tests: `Test/M10Stop.lean` 1 (the token 1 s into the N = 14 encoding: interrupted within 1 s, no encoding running), 2
  (`(timeout := 1)` during it: the message within 1 s of the deadline), 3 (`solve_by_sat!`: no encoding running at the
  start of either phase), 6 (the stoppable encoder gives `encode`'s DIMACS text byte for byte, three option sets; a check
  that stops gives none), and the mutation checks (`encoder` fails 1 and 2, `wait` fails 3). The full encoding at N = 14
  takes about 5.3 s here.
- The stoppable encoder against the pure one, on the goal of 2.3 (`eval/m10/fix/EncStop.lean`, `enc_stop.log`): the
  same DIMACS text at every N of both phases; the stoppable one 7 to 8 % slower than the pure one in the same run (phase
  2, N = 10: 2,091 ms against 1,943), about the pure encoder's time before the change (2,125 ms in 2.3). Step 5 measures
  the speed on `Measure.lean`'s goals.

**3.5 Every other stage stops** (`524e4cc`, decision 3.3). Measured on this machine (`stageLog`): compiling 2 to 3 ms,
decoding 0.09 to 0.35 s at N = 12 to 20, the `exact` re-elaboration 3 to 6 ms; the pinned call's check is an encoding
and a solve, the slowest stage after the encoding. The compiler, the decoder and the re-elaboration reach Lean's own
checks (`whnf`, `isDefEq`, the elaborator's `Core.checkSystem`), which raise the interrupt when the token is set; the
pinned call's check stops through the encoder's and the solver's. **Deviation**: a first version added checks to the
compiler's and decoder's loops and to the re-elaboration's loop, with a mutant skipping them; test 4a (the token set
before the phase) still stopped in the compiler without them, so the mutant could not be caught: the checks were
redundant and were taken out, with the mutant. **The fix of 2.1's finding is here**: the compiler (`H`'s types,
`computeSig`) and the decoder read a constant with `getConstVal`, which does not wait for a theorem's proof, instead of
`getConstInfo`, which waited (60 s in 2.1) and could not be stopped. Tests: `Test/M10Stop.lean` 4a (the token set
before: interrupted in `#[compiling]`), 4b (the token 0.3 s into the pinned call's check, at N = 12: interrupted within
1 s); `Test/M10dFix.lean`, section 3 (a call whose list has a theorem that takes 4 s to prove, `(timeout := 2)`: proved;
with `getConstInfo` restored it failed with "stopped at N = 1 after 4.00 s").

**3.6 The solver's own time limit** (`d1c6a78`, decision 3.4). With a deadline and a solver whose file name is
`cadical`, the command line is `cadical -q -t S FILE` with S = the whole seconds left, rounded up, plus 2, so the solver
ends by itself if Lean's server dies; any other solver gets no `-t` (its options are unknown). An exit with status 0
and the line `c UNKNOWN` (CaDiCaL 2.1.2 at its `-t`: checked, 2.0 s on PHP(10)) is the time limit. `runSolverWith`
writes its own DIMACS text (the command line without a text given) with `toDimacsT` under the stop check. Tests:
`Test/M10dFix.lean`, section 2 (`[-q, -t, S, FILE]` with 31 ≤ S ≤ 32 at `(timeout := 30)`, `[-q, FILE]` at
`(timeout := 0)`, no `-t` for the slow test solver, the mutant `solverLimit` caught); `Test/M10Unknown.lean` with the fake
solver `Test/m10_unknown_solver.py` (prints `c UNKNOWN`, exits 0): `runSolverWith` gives the time limit, and so does the
call, with its message.

**3.7** `Test/run_all.sh` runs `Test/M10dFix.lean`, `Test/M10Stop.lean` and (with `SOLVE_BY_SAT_SOLVER` set to the fake
solver) `Test/M10Unknown.lean`, compiled.

#### Step 4: the documentation (`39be76e`, decision 5)

README: "Before you use it" after the opening paragraphs and in the contents (resource-intensive; not meant to stay in a
file; calls in different declarations run at the same time; what bounds a call and what does not, and the solver left
running if Lean's server dies); the list optional; the cancellation bullet of "How a call runs" (everything the call
started stops within about a second; calls in different declarations run at the same time); the tip "Replace the call
by its `exact` term" first (it replaces "Keep the pinned call"); the troubleshooting entry "The computer stays busy
after an edit, or after the editor was closed" (`pgrep -a cadical`, `kill <pid>`, restarting Lean's server). Both
docstrings begin with the same points; `solve_by_sat!`'s says it can take twice the time. A sentence first written
in the cancellation bullet, "Lean shows the messages of a file in order", was taken out before the commit: step 5's
display check showed that the order effect of 2.4 was the `getConstInfo` wait, not Lean (below).

#### Step 5: checking the fix (tree `3b11268`)

**Abandoned work, after** (the four probes of 2.3 repeated, `probe/*_after.{log,csv}`; before and after read by the same
script, `eval/m10/fix/probe_summary.py`: the worker's CPU time at the last sample before the stop, its growth after it,
and the last time it grew):

| run | CPU after the stop, before → after | CPU last grew, after the stop | peak memory, before → after | `cadical` from 2 s after |
| --- | --- | --- | --- | --- |
| `edit`: the call replaced during phase 2's N = 7 encoding | +0.85 s → **+0.13 s** | 1.13 s → **0.10 s** | 1.87 → 1.81 GB | 0, 0 |
| `edit14`: the N = 14 encoding, the call replaced at 3 s | +3.13 s → **+0.56 s** | 3.13 s → **0.58 s** | 2.44 → 1.98 GB | 0, 0 |
| `limit`: `(nodes := 10) (timeout := 1)` | +1.25 s → **+0.25 s** | 1.32 s → **0.28 s** | 2.04 → 1.81 GB | 0, 0 |
| `limit14`: `(nodes := 14) (timeout := 2)` | +3.08 s → **+0.27 s** | 2.88 s → **0.25 s** | 2.43 → 1.97 GB | 0, 0 |

(The "before" figures differ a little from 2.3's table, which took the CPU time at the edit itself rather than at the
last sample before it.) In every run the worker's CPU stops growing within 0.6 s of the stop, against the "about 2 s"
of the requirement; what remains after an edit includes the edited file's own elaboration. No `cadical` was left. The
largest gap between two checks of the stoppable encoder (`eval/m10/fix/EncGaps.lean`, `enc_gaps.log`) is 9.9 ms in an
encoding and 14.9 ms in a DIMACS text (both at N = 14 in phase 2, 9.8 million clauses); at N = 6 to 10 it is 1.4 to 7.9 ms.

**The display, after** (2.4 replayed, `display_after.{log,jsonl,csv,txt}`; `display_before.txt` is 2.4's read by the
same script). **No proof message that the call's final state does not have, and none followed by an error.** The
differences: `myAddZero'`'s proof is shown at **0.96 s** (before: 120.32 s), and again at once after each edit above it
(30.24, 60.34, 150.22 s); `myAddSucc` and `myAddComm` now encode in phase 1 at once (no wait for `myAddZero`), and are
still not proved (each phase runs to its time limit; the file has no proof of them at these sizes). `myAddZero` is
proved in phase 2 as before (121.85 s). After the last edit the worker was idle within 0.31 s; no `cadical` left.

**The off-switch scripts**: all seven pass, 194 DIMACS files byte-identical (`m8c1` 54, `m9a4`, `m9b`, `m9a5`, `m9c`,
`m9c2` 20 each, `m9b2` 40).

**The encoder's speed** (`eval/m10/precompile/Measure.lean` compiled, one run at a time; before: `measure_before.jsonl`
at tree `3bb7846`, the pure encoder; after: the pure encoder `measure_after.jsonl` and the stoppable encoder the call
uses with a time limit, `M10_ENCODER=stop`, `measure_after_stop.jsonl` and `measure_after_stop2.jsonl`;
`eval/m10/fix/measure_cmp.py`). Pooled ratio over the 67 (goal, N) whose encoding took at least 10 ms before; the DIMACS
text the same at all 100 (goal, N) in every run:

| goal | pure after/before (median) | stoppable, run 1 | stoppable, run 2 |
| --- | ---: | ---: | ---: |
| M2 le_trans | 1.000 | 1.000 | 1.045 |
| M9 not_le | 1.000 | 1.049 | 1.053 |
| M9 rewrite_trans | 0.987 | 1.040 | 1.042 |
| M9 m9b_nested | 0.991 | 1.030 | 1.050 |
| M10Heartbeats trichotomy | 0.997 | 1.037 | 1.041 |
| bench order_le_or_lt | 1.000 | 1.045 | 1.057 |
| bench set_nonempty_mono | 1.000 | 1.056 | 1.059 |
| bench2 gen_shift | 1.000 | 1.052 | 1.053 |
| bench3 strong_basic | 1.000 | 1.054 | 1.057 |
| bench4 split_basic | 1.000 | 1.049 | 1.066 |
| **pooled** | **0.995** | **1.042** | **1.045** |

Under the stop rule's 1.10: the stoppable encoder costs about 4 to 5 %, the pure one nothing.

**The 54 re-elaboration goals** (`Test/M10TryThis.lean`, compiled, 7 s): all pass (step 3.3's counts).

**The full `run_all`** (compiled, detached with `Test/m10_runall.sh`, `eval/m10/run_all_10dfix.log`): **exit status 0**,
90 min (5,458 s; 10c's: 5,447 s), tree `3b11268` (dirty: NOTES, TESTING.md and untracked files outside the build).
Against 10c's record (`Test/m10_logcmp.py eval/m10/run_all_10c.log eval/m10/run_all_10dfix.log`): 6 normalized
differences, all added lines: the three headers of the new tests (`Test/M10dFix.lean`, `Test/M10Stop.lean`,
`Test/M10Unknown.lean (fake solver)`), and three feedback lines ("N = 1 … solving…" to "N = 3") from `Test/M10TryThis.lean`'s
new test of the summary's "exact term left out" line, which turns `feedback` on (the lines go to the standard error
stream). No line of 10c's record changed or was lost.

#### Step 6: summary

- **Finding 1**: fixed (3.3). The owner's goal, as written, now gets
  `(expose_names; exact Eq.trans (mySuccAdd n zero) (congrArg (fun y => y.succ) a_ih))`, which elaborates.
- **Finding 2**: fixed (3.4 to 3.6). After an edit or at the time limit, the worker stops within 0.6 s (before: up to
  3.1 s of encoding), with no `cadical` left. CaDiCaL also stops by itself 2 s after the call's deadline if Lean's server
  dies. `solve_by_sat!`'s phase 2 starts with no encoding running. The "proof, then fails" display was not reproduced in
  either replay. Two of Lean's effects can look like it: an edit restarts every call below it, and calls share the
  processor.
- **Found on the way**: in Lean 4.36, `getConstInfo` waits for a theorem's proof, and the wait cannot be cancelled. In
  the owner's file this cost each `solve_by_sat!` that listed `myAddZero` its whole phase 1. It is fixed with
  `getConstVal` (3.5), and the same wait explains the late messages of 2.4.
- **The documentation** (decision 5): README "Before you use it", the troubleshooting entry, both docstrings.
- Not changed: the CNFs (194 off-switch DIMACS byte-identical, the stoppable encoder's text equal to `encode`'s), the
  class of proofs, any default. The encoder with a time limit is about 4 % slower (pooled 1.042 and 1.045; limit 1.10).

Regression: `Test/run_all.sh` (compiled) exit status 0, `eval/m10/run_all_10dfix.log`; against 10c's record only the new
tests' lines are added; off-switch scripts byte-identical; the 54 re-elaboration goals pass.


### 10d-fix-2: findings 3 to 5 and the features (M10_PLAN 7.6; 15 December 2026)

The owner's findings 3 to 5 (`TESTING.md`) and the three features added to 1.0.0 on 15 December; the decisions are
amendment 7.6. The plan was edited as given (md5 `96888d503d44f04884a804b6ad3d9d14`, commit `dd0ec52`); the owner's
test file `eval/m10/owner/Test1.lean` was checked (md5 `eeba08ca5cd074cd341d08e0d85c2415`). Everything below ran on the
milestone 10 machine (Intel Core i5-10400, 31 GiB, no swap), on branch `m10`; the work after step 2 was done in a
worktree on a branch `fix2-wip` made from `m10` and merged back, so that the step 2 record ran undisturbed.

#### Step 2: the changeover of the tests (7.6.2, step 1)

`Test/m10fix2_changeover.py` rewrote every call option `(X := v)` of the Lean tests into `set_option solve_by_sat.X v
in` before the tactic, on the same line (a list becomes the string of its full names, such as `"Nat.strongRecOn"`), and
kept `nodes`, `maxNodes`, `timeout` and `classical` in the call. It reads the files with a small lexer and changes only
code and string literals (a `#reelab` call inside a string included), never comments, and checks that every comment is
unchanged. `README.md` and `Test/Readme.lean` were left for step 7 (the README's text is checked verbatim). Its report,
`eval/m10/fix2/changeover_report.txt`: 226 calls converted in 11 files, 3 kept as they were, because a rule reads the
call's own options there: `(classical := true)` with `(byCases := false)` (`M10Classical`, twice: "the call's own
switches win") and `solve_by_sat! … (induction := false)` (`M10Bang`: "options in the call apply to both phases").
Those three were rewritten by hand in groups in step 6.1 (`(classical := false)` and `(classical := byContra)` under
`set_option solve_by_sat.classical true`; `solve_by_sat! … (cases := false)`).

Two kinds of guarded text changed with the changeover, as a consequence of moving options out of the call, not by a
change of the tactic: the pinned call is computed against the options in scope, so an option set by `set_option`
before the call is no longer written in it. (1) `Test/M10TryThis.lean`: the `#reelab` lines now say
"pinned `set_option solve_by_sat.induction true in solve_by_sat [] (nodes := 4)` ok" (24 lines; `#reelab` takes the
`set_option … in` prefix of the call and re-elaborates the pinned call with it), and the test of the pinned call's
filter now shows `[apply] solve_by_sat [] (nodes := 3)` (the filter is still tested through `solve_by_sat!`'s phase 2,
whose options are not in scope); (2) `Test/M10Heartbeats.lean`: the pinned call `[apply] solve_by_sat
[Nat.lt_or_lt_of_ne] (nodes := 7)` (its `(byCases := true)` now comes from the scope).

The record: `run_all` detached (`Test/m10_runall.sh`), `eval/m10/run_all_fix2_tests.log`, **exit status 0** (89 min,
tree `6a02f6e`); `python3 Test/m10_logcmp.py eval/m10/run_all_10dfix.log eval/m10/run_all_fix2_tests.log`: 903 and 903
lines, **0 normalized differences** (only `Test/M9b2Lean.lean`'s positions moved, by 0 or −1 lines). So the tests give
the same results with the options as settings, and the work went on.

#### Step 3: leftovers

1. `CLAUDE.md` gives M10_PLAN's md5 and amendment (`96888d50…`, amendment 7.6), commit `3534364`.
2. The bundled CaDiCaL 2.1.2 with `-q -t 1` on PHP(10), the pigeonhole problem of 11 pigeons in 10 holes (`p cnf 110
   561`, md5 `97244c92…`), `eval/m10/fix2/cadical_t.txt`: wall 1.00 s, **exit status 0, standard output `c UNKNOWN`**,
   standard error empty. So `c UNKNOWN` with exit 0 is what this CaDiCaL prints at its time limit, as 10d-fix assumed
   (`Test/M10Unknown.lean` tests it with a fake solver): no change to the tactic.

#### Step 4: finding 3

**4.1 The reproduction.** Files in `eval/m10/fix2/`. `repro.py LABEL [serve [FILE]]` runs a file under the 24 GB cap
and `strace -f -tt -e trace=clone,clone3,fork,vfork,execve` (process creation, with every failing call), samples the
Lean worker's `VmSize`, `VmRSS`, `VmData` and the system's `CommitLimit`, `Committed_AS` every 50 ms, and writes
`repro_LABEL/summary.txt`; with `serve`, the file is opened through `lake serve` by the language-server probe
(`lsp_probe.py --serve`), as the editor opens it. `Repro.lean` is `Test1.lean` with the call of its line 49
(`solve_by_sat [myAddSucc] (maxNodes := 12) (timeout := 180)`) in place of the `have` proof; `Repro3.lean` also has the
two calls of lines 105 and 112 (finding 3, 15 December) in place of their `rw` chains, so three calls run at once.
`vm.overcommit_memory` was set to 0 for the runs labelled `oc0` and back to 1 after each (checked: 1 at the end).

| run | setting | how | outcome | worker's peak VmSize / VmData / VmRSS (GB) | failed process creations |
| --- | ---: | --- | --- | --- | ---: |
| `oc0` | 0 | `lake lean Repro.lean` | proved at N = 9, 139 s | 16.6 / 15.8 / 2.0 | 0 |
| `oc0_serve` | 0 | `lake serve`, `Repro.lean` | proved at N = 9 | 22.9 / 22.0 / 2.0 | 0 (4 `execve` ENOENT: `lake` looked up on `PATH`) |
| `oc0_serve3` | 0 | `lake serve`, `Repro3.lean` (3 calls) | line 53 proved at N = 9 (149 s); lines 105 and 112 time limit (60 s) at N = 8 and 7, with the summary | 26.1 / 25.4 / 2.6 | 0 (the same 4) |
| `oc1` | 1 | `lake lean Repro.lean` | proved at N = 9, 142 s | 17.7 / 16.9 / 2.0 | 0 |
| `oc1_serve3` | 1 | `lake serve`, `Repro3.lean` | as `oc0_serve3` | 26.1 / 25.4 / 2.6 | 0 |

**Finding 3 did not happen on this machine**, with either setting: no process creation failed, and every call ended
with a proof or the time limit and its summary. What the runs show:

- **The solver is started by `fork`.** Before each `execve` of `cadical`, the worker's thread calls
  `clone(child_stack=NULL, flags=CLONE_CHILD_CLEARTID|CLONE_CHILD_SETTID|SIGCHLD)`: a full copy of the process, without
  `CLONE_VM` (not `vfork` or `posix_spawn`). This is Lean 4.36's `IO.Process.spawn` (its runtime imports `fork`,
  `execv`, `execvp`, and neither `vfork` nor `posix_spawn`).
- **The worker reserves far more than it uses**: VmData 15.8 GB under `lake lean`, 22.0 GB in the editor, 25.4 GB with
  three calls at once in the editor, while its resident memory stays at 2.0 to 2.6 GB (`Committed_AS` 37.7 GB at the
  peak).
- **Linux's rule, measured** (`forktest.py`, `forktest.txt`): a process that reserves private writable mappings it
  never touches, then forks. With `vm.overcommit_memory = 0`, the fork succeeds with 20, 30 and 31 GiB reserved and
  **fails with ENOMEM (errno 12, "Cannot allocate memory") with 40 GiB (20 + 20) and 48 GiB (16 × 3)**; with 1, every
  fork succeeds. In mode 0 the kernel charges the copy with the parent's accountable memory (about its VmData) and
  refuses it when that exceeds the machine's memory and swap together (here 31.3 GiB, no swap).

So the most likely cause of finding 3: on the owner's computer (`vm.overcommit_memory = 0`, about 30 GB), the editor's
worker reserved more than memory and swap together (three calls ran in the file, and the editor's worker reserves more
than `lake lean`'s), and the `fork` that starts the solver at N = 9 was refused with ENOMEM, which `IO.Process.spawn`
throws as `resource exhausted (error code: 12, not enough memory)` (Lean's message for errno 12). This is not
confirmed on the owner's computer: its memory and swap are not recorded, and this machine never reached the limit
(25.4 GB of 31.3). Where the reserved memory comes from (thread stacks, the allocator's per-thread heaps, mappings kept
after a large encoding) was not established.

**4.2 Every error while solving ends the call with the summary** (commit `217e1e2`, fixed in `b2f12f0`). `runSolverWith`
became `runSolverCore` with a stage (`writing the SAT problem`, `starting the SAT solver`, `reading the SAT solver's
answer`) kept in a reference; `runSolverStaged` returns the error with its stage. An exit status 255 whose standard
error starts with `could not execute external process` (Lean's child after a failed `execvp`) is an error while
starting the solver. The call ends with

```
solve_by_sat: an error at N = 9 while starting the SAT solver: resource exhausted (error code: 12, not enough memory)
The call stopped there. What to do: split the goal into smaller steps with `have`, give a smaller N (`(nodes := N)`
or `(maxNodes := k)`), or use fewer lemmas or options; see "An error while solving" in the README's Troubleshooting.
```

then the summary, whose line for that N says `an error while starting the SAT solver`. Testing-only option
`solve_by_sat.solveErrorMutant` (`write`, `start`, `read`) injects an IO error at that stage. Tests
(`Test/M10Fix2.lean`): the error at each stage, in the N search and with `(nodes := N)`, with feedback off, and in
`solve_by_sat!`; `runSolverStaged` on a missing solver; `Test/M10Fix2Solver.lean` (with
`SOLVE_BY_SAT_SOLVER=/nonexistent/cadical`): both tactics end with the stage, the message and the summary.
**In `solve_by_sat!`, an error in phase 1 gives way to phase 2**, as a time limit or "no proof" does. This is right, I
think: phase 2 starts again from the least N, so it can find a proof below the N where phase 1 failed, and a lasting
error (a missing solver) repeats in phase 2, so the call still ends with both phases' messages. The other way (stop at
the first error) would hide proofs phase 2 finds; it is the owner's to choose.

**4.3 A proposal, not built: start the solver without `fork`.** Lean 4.36 has no other way to start a process
(`IO.Process.spawn` forks, then `execvp`), so the tactic would need its own, in C, through the package's FFI:

1. **`posix_spawn` (recommended).** A small C file in the package (`lean_lib` with `extern_lib`, or `moreLinkArgs` with
   a compiled object; `precompileModules` already builds a shared library) exposing `solve_by_sat_spawn(path, args,
   stdout_fd)` that calls `posix_spawn`. glibc implements it with `clone(CLONE_VM | CLONE_VFORK)`: the child shares the
   parent's memory until it execs, so nothing is charged, whatever the parent has reserved, under every setting of
   `vm.overcommit_memory`. The tactic would keep its own pipe for the solver's output, the process id for the kill on
   cancellation (`runSolverWith`'s token), and `waitpid`. Cost: C code in a pure-Lean package (built with Lean's
   bundled `clang`, so no new requirement on the user), and its tests (start, output, exit status, kill, a missing
   solver).
2. **A small helper process**, started once by the tactic while the worker is small (the first call), which starts the
   solvers on request over a pipe. No C, but the helper's start is itself a `fork` of the worker (small at that point,
   not later), and a helper that outlives the server must be cleaned up: against 10d-fix's rule that nothing a call
   starts outlives it.

Either fixes only the solver's start; the temporary file and the reading of the answer do not fork. I recommend 1.

**4.4 Troubleshooting.** The README's entry for an error while solving (step 7) explains the message, each of the three
kinds of error, and, for `resource exhausted (error code: 12, …)`, how Linux treats `fork` under each setting of
`vm.overcommit_memory`, as a fact about Linux: it does not tell the user to change the setting.

#### Step 5: finding 5

The pinned call leaves out an empty list (`pinnedCall`), in both tactics (`solve_by_sat (nodes := 6)`,
`solve_by_sat! … (nodes := 3) (cases := induction)`). The README's examples and the four docstrings write calls without
`[]` (37 lines of each of `README.md` and `Test/Readme.lean`), and "How a call runs" says once that the list may be left
out. Tests (`Test/M10Fix2.lean`): the pinned call of an empty list in both tactics, bare and with options, re-elaborated
and closing its goal. Guarded texts that changed by this decision: `Test/M10dFix.lean` (5 "Try these" blocks),
`Test/M10TryThis.lean` (5 blocks and 30 `#reelab` lines).

#### Step 6: the features

**6.1 Grouped options** (7.6.2; commits `f78e17b`, `b2f12f0`, `6daea22`). The call takes `only`, the list (optional),
then the options in any order: `nodes`, `maxNodes`, `timeout`, and the groups `rewrite` (`false`, `iff`, `true`,
`middle`, `liberal`), `cases` (`false`, `true`, `induction`, `[p₁, …]`) and `classical` (`false`, `byCases`,
`byContra`, `true`), with the switches of 7.6.2's table (`RewriteLevel`, `CasesLevel`, `ClassicalLevel` in
`Tactic.lean`). A group given in the call sets all its switches; one not given leaves them as the settings in scope
have them; `classical`'s setting still turns on both of its switches when the call does not give the group. An option
given twice is an error (`solve_by_sat: the option `nodes` is given twice`); the testing-only option
`solve_by_sat.argsMutant = "repeat"` removes the check (the mutation check: the call is then accepted). The old single
switches are no longer call options (a parse error); they stay as settings. `solve_by_sat!`'s phase 2 raises `rewrite`
from `true` to `middle` and `cases` from `true` to `induction` (with its proof fields), and keeps any other value; its
label names what it raised (`phase 2 (with rewrite := middle and cases := induction)`). The pinned call writes each
group whose switches differ from what a pasted call would get (with milestone 10's filter: only when the proof uses
what it adds, or when it turns something off), and as `set_option solve_by_sat.X v in` lines before the call the
switches no group value expresses (such as `rewriteMiddle` without `rewrite`). Tests: `Test/M10Groups.lean` (every
value's switches, any order, the repeated-option error and its mutation, the raising, the settings), and the pinned
calls of each group re-elaborated in `Test/M10TryThis.lean` and `Test/M10Fix2.lean`.

**6.2 The attribute `@[solve_by_sat]`** (7.6.1; commits `6ecf592`, `c6e6cd1`). Declared with core's
`register_label_attr solve_by_sat` (Lean 4.36, `Lean/LabelAttribute.lean`): a scoped environment extension, so
`@[solve_by_sat]` (global), `attribute [local solve_by_sat] c` and `@[scoped solve_by_sat]` work as for any attribute,
and **`attribute [-solve_by_sat] c` is supported**: its `erase` removes the name from the current state, which lasts to
the end of the section or file (it does not reach files that import this one; the tests check the section case and a
global tag removed in its own file). `Lean.labelled` gives the tagged names in scope; the tactic sorts them by name
(`taggedConstants`). Every call uses them after its list (H = the listed constants, then the tagged ones not listed, by
name), so the CNF does not depend on the order of tagging (`Test/M10Attr.lean` compares the exported problems: tagged
in two orders, and listed, the same clauses); `solve_by_sat only [h]` uses its list alone. The summary has the line
`tagged constants (@[solve_by_sat]): k in the call, j used by the proof`, `verbose` lists them, and the pinned call
lists the constants the proof used, with `only` when tags are in scope. A tagged constant the compiler rejects is left
out with a note (`solve_by_sat: the tagged constant Nat is left out:` and the reason), the call going on; **a listed
constant the compiler rejects is still an error** (as since milestone 2), where 7.6.1 says "as a listed one is": a
deviation, since an error for a listed constant is the documented behaviour (the README's Troubleshooting shows it,
and `Test/Readme.lean` guards it).

**6.3 Export and import** (7.6.3; commits `b2f12f0`, `d1fde08`). `solve_by_sat_export "path" […] (nodes := N)
(options…)` (N required) builds the call's SAT problem at N as the tactic does and writes it in DIMACS, after comment
lines: `c version 0.1.0` (`packageVersion`, which a test checks against `lakefile.toml`'s `version`), `c N`, `c options`
(every switch), `c lemmas`, `c tagged`, `c variables … clauses …`, `c fingerprint` (FNV-1a, 64 bits, of the clause
lines). It reports the counts and the size, and leaves the goal (the goal's type is read without assigning the goal:
the first version did assign it, found by `M10Attr`). When the node bounds exclude every proof, it writes nothing and
says so. `solve_by_sat_import "path" […] (nodes := N)` builds the same problem again, reads the solver's output (`s
SATISFIABLE` and `v` lines, or bare literals), refuses a variable outside the problem or a missing one, checks every
clause, then decodes, checks and closes the goal as the tactic does, and offers the `exact` term and the pinned
`solve_by_sat` call. A refusal says that the assignment does not satisfy the SAT problem built from this call, names the
clause or variable, and lists what could differ from the export (the lemmas, the tags in scope, N, the options, the
version). `s UNSATISFIABLE` gives the solver's answer, unchecked. Testing-only option `solve_by_sat.importMutant =
"check"` removes the clause check (the mutation check: the broken assignment is then not refused as such). Tests
(`Test/M10Export.lean`): export, solve with the bundled CaDiCaL, import (proof, axioms, suggestions); two exports give the
same file; the goal unchanged; a broken clause refused, and the mutation; another N refused; `s UNSATISFIABLE`; bare
literals; the early exit; N required; the path relative to the directory Lean runs in; the version.

#### Step 7: documentation

`README.md` and `Test/Readme.lean`, changed together (commits `2901d93` and after; `readme_check.py`: 18 Lean blocks, 5
with their messages, 0 failures; `Test/Readme.lean` compiled, 13 s):

- "How a call runs" gives the call's form, says once that the list may be left out, that options come in any order and
  that one given twice is an error; every example is written without `[]`.
- "The options": a table of the plain options and the groups, a table per group (value, what it adds, its cost from
  SPEC 7.6's clause counts), the classical moves; "Settings for advanced use": every setting with its default and what
  it does, and the testing-only ones named.
- "Tagging lemmas" (new): the scopes, `only`, the order, the pinned call, the left-out note, and the warning of 7.6.1,
  which is also in "Before you use it" and in the first paragraph of each of the four docstrings.
- "Exporting the SAT problem" (new): the example (compiled in `Test/Readme.lean` with the bundled solver run between the
  two blocks, and the files removed after), the shell step, the import's checks and messages, where a relative path
  resolves, the file sizes: about 22 MB per million clauses, measured after the record of step 8 on W1 of step 9 exported at
  N = 9 (246,658 variables, 2,836,221 clauses, 62,534,814 bytes, 22.0 bytes a clause; small problems take less, about
  17 bytes a clause for `M10Export`'s 12.1k clauses). The first text said "about 25 MB per million clauses (60 MB at 2.8
  million)", an estimate; README and the export's docstring now give the measurement (`eval/m10/fix2/exportpath.txt`).
- Where a relative path resolves in the editor, checked after step 8's record: `lsp_probe.py --serve` on
  `eval/m10/fix2/ExportPath.lean` (an export to `exportpath_probe.cnf`), with `lake serve` started at the project's
  root as an editor starts it, wrote the file at the project's root, not beside the source file in
  `eval/m10/fix2/` (`eval/m10/fix2/exportpath.txt`). Under `lake lean`, `Test/M10Export.lean` checks the same. The
  README's text ("the project's root under `lake build` and `lake lean`, and in VS Code the folder the editor opened")
  stands.
- Tips: finding 4's tip first: how many nodes a proof costs, that rewriting past about 7 or 8 nodes is often slow, and to
  split with `have`, with a self-contained `MyNat` example (compiled): one call `solve_by_sat [add_succ]` reaches the
  time limit at N = 8 (2.1M clauses, 60.1 s, shown as text: where it stops depends on the machine), the split proof's two
  calls are proved at N = 4 (0.7 s) and N = 6 (9.2 s). The "no proof" and time-limit entries of Troubleshooting point to
  it.
- Troubleshooting: the entry "an error while solving" (finding 3) replaces the solver entry.
- The four docstrings start with the "Before you use it" paragraph and describe the README's options; the option
  descriptions name the group that sets each switch.

Guarded texts of `Test/Readme.lean` that changed: none of the five marked blocks' messages changed. Blocks changed by
decision: `(induction := true)` → `(cases := induction)` (twice), `(induction := true) (inductionUsing :=
[Nat.strongRecOn])` → `(cases := [Nat.strongRecOn])`, `(byCases := true)` → `(classical := byCases)`; new blocks: the
tagging example, the export and import, the `MyNat` tip.

#### Step 8: checks

- **The off-switch scripts** (in `run_all`): every one byte-identical (54 of 54 against `eval/m8b/dimacs_md5.txt`,
  four times; 20 of 20 for 9a-4, 9b, 9a-5, 9c, 9c-2; 40 of 40 for 9b-2). The CNF is unchanged.
- **The 54 re-elaboration goals** (`Test/M10TryThis.lean`, compiled, in `run_all`): all pass; each pinned call (now
  in groups and without an empty list) and each `exact` term is re-elaborated and closes its goal.
- **The full `run_all`** (detached, `Test/m10_runall.sh`), `eval/m10/run_all_10dfix2.log`: **exit status 0**, 90 min,
  tree `176b3d1`. `python3 Test/m10_logcmp.py eval/m10/run_all_fix2_tests.log eval/m10/run_all_10dfix2.log`: 903 and
  955 lines, 58 normalized differences, each explained:
  - 2 lines: `solve_by_sat!`'s phase-2 label, `(with rewriteMiddle, induction and its proof fields)` →
    `(with rewrite := middle and cases := induction)` (`M10Bang`, `M10Timeout`'s feedback on stderr): step 6.1's label.
  - 52 lines added: the new test files `Test/M10Fix2.lean` (step 4.2 and 5), `Test/M10Fix2Solver.lean` (4.2, a solver
    that cannot be started), `Test/M10Groups.lean` (6.1), `Test/M10Attr.lean` (6.2) and `Test/M10Export.lean` (6.3):
    their feedback lines on stderr, the export lines and the suggestions.
  - 1 line: `readme check: 14 Lean blocks` → `18 Lean blocks` (step 7's new blocks: tagging, export, import, the
    `MyNat` tip), 5 with their messages, 0 failures as before.
  - No other line differs: every earlier test gives the same results.
- **After the record**, two things changed, neither of them code: the README's and the export docstring's file size
  (step 7, measured) and the probe of the relative path (`eval/m10/fix2/ExportPath.lean`, `exportpath.txt`). The
  library was rebuilt (the docstring) and `Test/M10Export.lean`, `Test/Readme.lean` and `readme_check.py` pass again.

#### Step 9: chains of rewrites (7.6.5)

`eval/m10/fix2/Chains.lean`: the definitions and proved lemmas of `Test1.lean`, copied as they are, and group W, the
`succ` cases of `myAddAssoc` (W1), `myMulSucc` (W2), `myDistrib` (W3) and `myMulAssoc` (W4), each stated as a theorem
with its `ih` as a hypothesis, called with the lemmas of the owner's own call and the pre-registered options (the
defaults, `(maxNodes := 14) (timeout := 900)`). `check_W1` to `check_W4` re-prove each owner's theorem by induction and
check with `guard_target =ₐ` and `guard_hyp ih :ₐ` that its `succ` case is the goal stated (checked with the calls
replaced by `sorry`). `chains_run.py` ran each goal alone (the other three calls replaced by `sorry`), compiled, under
the 24 GB cap, one at a time, with nothing else running; `chains_report.py` writes `CHAINS.md` from the logs (it
regenerates byte-identically: md5 `34c257e7…` twice). The runner's first version read the feedback lines from the
standard error stream, where `lake lean` does not put them (they are on its standard output, with the messages), so its
records have no per-N lines; the report reads them from the logs, which keep everything, and the runner was fixed.

| goal | rewrites by hand | outcome | the last N | wall | memory.peak / peak RSS |
| --- | ---: | --- | --- | ---: | --- |
| W1 `myAddAssoc` | 4 | **proved at N = 9**, minimal | N = 9: 2.8M clauses, 8.3 s (N = 8: 2.1M, 101.8 s) | 138 s | 1.3 / 2.0 GB |
| W2 `myMulSucc` | 8 | time limit at N = 9 | N = 9: 6.8M clauses, stopped after 441.9 s | 901 s | 2.5 / 2.3 GB |
| W3 `myDistrib` | 5 | time limit at N = 10 | N = 10: 7.3M clauses, stopped after 668.9 s (N = 9: 5.6M, no proof) | 901 s | 2.6 / 2.4 GB |
| W4 `myMulAssoc` | 4 | **proved at N = 9**, minimal | N = 9: 4.9M clauses, 42.5 s | 186 s | 1.8 / 2.2 GB |

So **one call finds the owner's two chains of four rewrites** (in 2 to 3 minutes, with a 900 s limit; both past the
default 60 s), and not the chains of five and eight rewrites within 15 minutes. W1 and W4 are the calls that gave
finding 3 on the owner's computer; here, run alone, neither went above 2.6 GB. W1's proof has 9 nodes, within the default
`maxNodes` (10), but under the default time limit (60 s) the search stops at N = 8 (step 7's tip).

#### Deviations and decisions to confirm

1. **Finding 3 was not reproduced** on this machine (step 4.1): no process creation failed with
   `vm.overcommit_memory = 0`, under `lake lean`, in the editor, or with three calls at once. The closest alternative,
   done instead: the solver's start measured (`fork`, the worker's reserved memory), and Linux's rule for `fork` under
   each setting measured directly (`forktest.py`). The cause stated above is the most likely one, not a confirmed one.
   The owner allowed `sudo` without asking (the prompt said to ask before setting `vm.overcommit_memory`); the setting
   was set to 0 for each `oc0` run and to 1 after it.
2. **`solve_by_sat!` with neither group `true`**: phase 2 would repeat phase 1, so it is not run, and the error says why
   (`solve_by_sat!: no proof in phase 1; phase 2 was not run, because the call's `rewrite` and `cases` are not `true`,
   so it would repeat phase 1.`). 7.6.2 does not say what happens then.
3. **The pinned call and switches no group expresses** (such as `rewriteMiddle` on with `rewrite` off, set in scope):
   written as `set_option solve_by_sat.X v in` lines before the call, one per switch that differs, as 7.6.2 says for
   settings no group expresses.
4. **A listed constant the compiler rejects is still an error**; only a tagged one is left out with a note (6.2 above).
5. **The changeover kept three calls** (step 2) whose test reads the call's own options; they were written in groups in
   step 6.1, with their texts adjusted to the groups' rules.
6. **Commits**: the features were first committed as unbuilt `[wip]` code commits while the step 2 record ran (nothing
   could be built then), then built; the build fixes of 4.2, 6.1 and 6.2 are in the 6.3 code commit (`b2f12f0`, which
   says so), and each feature's tests are in their own commit.
7. **README, finding 4's tip**: the single call that fails is shown as text with its messages, not as a compiled block,
   because where it stops depends on the machine's speed (a compiled block must give exactly its messages); the split
   proof is compiled.
8. **Step 9's runner** parsed the feedback lines from the wrong stream (see step 9); the data were complete in the logs,
   nothing was rerun.
9. **Two checks after step 8's record** (the relative path in the editor, the file size of a large export): done after
   the record so as not to run anything beside it; they changed the README's file size and a docstring, nothing else.

Not changed: the CNFs (the off-switch scripts byte-identical), the class of proofs, any default.

Regression: `Test/run_all.sh` (compiled) exit status 0, `eval/m10/run_all_10dfix2.log` (tree `176b3d1`); against the
changeover's record `eval/m10/run_all_fix2_tests.log` (exit status 0, 0 differences from 10d-fix's), only the phase-2
label, the new tests' lines and the README check's block count differ; off-switch scripts byte-identical; the 54
re-elaboration goals pass.

### 10d-fix-3: the solver without a fork (M10_PLAN 7.7; 15 December 2026)

Finding 3's cause, fixed: the SAT solver is started with `posix_spawn`, through a small C file in the package, so that a
Lean process that has reserved more memory than memory and swap together can still start it under
`vm.overcommit_memory = 0`. On the milestone 10 machine, branch `m10`, from `7e47c1c`; plan edited as given (md5
`c4f9c93d78ff1fde821eb7582f283e49`, commit `93da1c1`).

#### Step 2: what was found first

Checked on a scratch package (a `precompileModules` library with one `@[extern]` function in C), then on this one.

- **Lake 5.0.0 and a C file.** `lakefile.toml` cannot express it: a C object must be built by a custom `target`, whose
  body is Lean code (`FetchM (Job FilePath)`), and TOML has no build code. So the package has a **`lakefile.lean`** now
  (the TOML file removed): every library and executable of the TOML file as it was (same names, roots,
  `precompileModules`, `supportInterpreter`, `version` 0.1.0, `SolveBySat` the default target), plus
  `target spawn.o` (`buildLeanO`) and `moreLinkObjs := #[spawn.o]` on `SolveBySat`. All 24 targets build (`lake build`
  of the 5 libraries, `SolveBySat:shared` and the 19 executables, 167 jobs); the executables contain the C functions.
  Of the three ways Lake offers:
  - `extern_lib` (deprecated in Lake 5.0.0's README): its library was **not** linked into the library's shared library
    (`libFfi_Ffi.so: undefined symbol`, in `lake lean` and with `--plugin`);
  - `moreLinkLibs` with a shared-library target: not linked either (Lake links such libraries only on Windows,
    `linkDeps := Platform.isWindows`, and expects them loaded beforehand);
  - **`moreLinkObjs`: linked into the library's static library (`recBuildStatic`) and its shared library
    (`recBuildShared`)**, so the executables, `lake lean`, `--plugin=.lake/build/lib/libSolveBySat_SolveBySat.so`,
    and the editor all have the symbols. Lake loads a library's whole shared library for every import from **another**
    library or package (`fetchImportLibs`: "modules from other libraries are loaded as part of the whole library"):
    the test files, `Test/Readme.lean`, a user's project. Only inside the `SolveBySat` library itself does Lake load
    each module's own shared library (`Module.recBuildDynlib`), and those leave out `moreLinkObjs` (Lake's comment: to
    avoid duplicate symbols on Windows). So a module of `SolveBySat` that ran the solver while it was elaborated would
    stop with `undefined symbol: solve_by_sat_spawn` (seen on the scratch package); none does (`SolveBySat` runs no
    tactic call), and none may.
- **The compiler.** `buildLeanO` compiles with the toolchain's own `clang` and its flags (`-I <toolchain>/include`
  for `lean/lean.h`, `-fPIC`, `-fvisibility=hidden`, and the internal flags that point it at the toolchain's own
  sysroot). That `clang` sees `lean/lean.h` and the compiler's built-in headers (`stddef.h`, `stdint.h`, …) but **no
  system C headers**: `#include <unistd.h>` fails (`'unistd.h' file not found`), on this machine too, although glibc's
  headers are installed. (`buildO` with the plain flags fails earlier: `'stddef.h' file not found`.) So
  `SolveBySat/c/spawn.c` includes only `lean/lean.h` and declares the eight functions it uses itself
  (`posix_spawnp`, `posix_spawn_file_actions_init`/`_destroy`/`_addopen`, `waitpid`, `kill`, `malloc`, `free`), with
  each platform's constants (`O_CREAT`, `O_TRUNC`, `ELOOP`, `ENAMETOOLONG`, `environ`, `errno`) for Linux and macOS,
  and an opaque 512-byte buffer for `posix_spawn_file_actions_t` (80 bytes in glibc and musl, a pointer on macOS).
  Linked against the toolchain's glibc stubs, `posix_spawnp` binds to `posix_spawnp@GLIBC_2.15`, the version that
  reports a failed `exec` as its return value. Nothing beyond elan is needed.
- **How `runSolverWith` used the child** (`runSolverCore`, `SolveBySat/Solver.lean`): the arguments `-q`, `-t S` (with a
  deadline) and the DIMACS file (a temporary file, removed at the end); `IO.Process.spawn` with standard input null and
  standard output and standard error piped, each read to its end on a dedicated thread; `tryWait` polled every 1 to 50
  ms against the cancellation token, `IO.checkCanceled` and the deadline; on a stop, `child.kill` (SIGTERM), `tryWait`
  for up to 1 s, then `kill -KILL` (itself a process started by `IO.Process.output`, so a second fork) and
  `child.wait`; after the exit, `c UNKNOWN` with status 0 is the time limit, status 255 with `could not execute external
  process` on standard error is a solver that could not be started, 10 or 20 is an answer, anything else an error.
  **Chosen: the simple form.** `posix_spawnp` with standard input from `/dev/null` and standard output and standard
  error opened on two temporary files (`posix_spawn_file_actions_addopen`), read when the child has exited; the pid for
  `waitpid(WNOHANG)` (the same polling) and `kill` (SIGTERM, then SIGKILL after 1 s, sent directly: no second process).
  It needs no pipes and no reader threads, so the C side is three short functions and the Lean side keeps its loop; a
  model is a few megabytes at most (7 bytes a variable), so a file costs nothing. The exit status is decoded as
  `IO.Process.Child.wait` does (128 + the signal for a signal: checked against it in `Test/M10Spawn.lean`).

#### Step 3: the code (commit `0dd23e4`)

- **`SolveBySat/c/spawn.c`** (192 lines, only `lean/lean.h` included): `solve_by_sat_spawn_available` (true where it
  was compiled for Linux or macOS), `solve_by_sat_spawn(cmd, args, out, err)` (`posix_spawnp`, so the solver is looked
  up on `PATH` as `execvp` does; standard input `/dev/null`, standard output and standard error opened on the two
  files by `posix_spawn_file_actions_addopen`; the environment inherited; returns the pid),
  `solve_by_sat_try_wait(pid)` (`waitpid(WNOHANG)`, retried on EINTR; the exit status decoded as Lean's
  `IO.Process.Child.wait` does: the status, or 128 + the signal), `solve_by_sat_kill(pid, sig)`. Errors come back as
  Lean IO errors with the system's message (`lean_decode_io_error`), except an `exec` that cannot run the program
  (ENOENT, EACCES, ENOEXEC, ENOTDIR, ETXTBSY, E2BIG, ELOOP, ENAMETOOLONG), which gives Lean's own message for that case,
  `could not execute external process 'cmd'` (so 10d-fix-2's message and its tests are unchanged; see the deviations).
  Elsewhere (Windows, any other system) the file builds stubs and `solve_by_sat_spawn_available` is false: the choice
  is made when the C file is compiled, as the plan asks.
- **`SolveBySat/Solver.lean`**: the four `@[extern]` declarations; `SolverChild` (pid, `tryWait`, `term`, `kill`,
  `output`, `cleanup`) built by `startSpawn` (`posix_spawn`, output in two temporary files read after the exit and
  removed) or `startFork` (`IO.Process.spawn` with pipes and the two reader threads, exactly as before);
  `SolverChild.killAndReap` (SIGTERM, `tryWait` for up to 1 s, then SIGKILL, then `tryWait` until reaped). The old
  `killAndReap` sent SIGKILL by starting `kill -KILL` (a second fork); the new path sends it directly; the fork path
  keeps the old way. `runSolverCore` takes `fork : Bool := false` (also `runSolverWith`, `runSolverStaged`) and starts
  the solver with `startSpawn` when `spawnAvailable ()` and not `fork`, else `startFork`; the rest of it (arguments,
  input file, polling, deadline, token, `c UNKNOWN`, exit status 255, 10/20, the model check) is unchanged.
  `solverStarts` records how each solver was started (`posix_spawn` or `IO.Process.spawn`). The old `runSolver` (used
  only by test executables: `test_m0`, `test_m1`, `test_m4`, the differentials) is unchanged: it is not the tactic's
  path.
- **`SolveBySat/Tactic.lean`**: the testing-only option `solve_by_sat.spawnMutant` (`"fork"`), passed as `fork` at
  the four places the tactic starts a solver (the N search, the fixed-N path and the two `outcomeLog` minimality
  loops), through `forkOf opts`.
- **`lakefile.lean`** (step 2), and `Test/M10Export.lean` reads the version from it (`version := v!"0.1.0"`; the file
  it read, `lakefile.toml`, no longer exists). `Test/M10Fix2.lean`'s comment on a path that cannot be started updated.

#### Step 4: the tests (commit `fb518ba`)

**Every test that runs the solver passes unchanged**, compiled: `M10Timeout`, `M10Cancel` (both with the test solver),
`M10dFix`, `M10Stop`, `M10Unknown` (the fake solver's `c UNKNOWN`), `M10Fix2`, `M10Fix2Solver` (with
`SOLVE_BY_SAT_SOLVER=/nonexistent/cadical`: 10d-fix-2's message, unchanged), `M10Export`, `Test/Readme.lean`, and the
whole `run_all` (step 8). New, `Test/M10Spawn.lean` (in `run_all.sh`, after `M10Fix2Solver`):

1. `spawnAvailable ()` is true here; `runSolverWith` records `posix_spawn`, with `fork := true` `IO.Process.spawn`;
   tactic calls (`check_starts`, a tactic that runs one and logs the record): the N search (3 starts), a fixed N (1),
   `solve_by_sat!` (3), all `posix_spawn`. **The mutation check:** under `set_option solve_by_sat.spawnMutant "fork"`
   the record says `IO.Process.spawn` and the check ("every start by posix_spawn") is false.
2. Both ways give the same exit status, standard output and standard error (`sh -c`: exit 3 with output on both streams;
   `kill -9 $$`, status 137 = 128 + 9; `wc -c` reads an empty standard input), and the same answers (PHP(4) UNSAT; a
   satisfiable CNF with one model, the same model).
3. Cancellation (the token after 0.5 s) and the deadline (0.5 s) on PHP(11), both ways: the outcome `cancelled` /
   `timeout`, the solver's `/proc/<pid>` gone (a zombie keeps it, so it was reaped), and no `cadical` process whose
   parent is this one (`/proc/*/stat`; checked by hand to see the running solver: one child while it runs, none after).
4. A solver that cannot be started, missing (`/nonexistent/cadical`) or not executable (a `.lean` file), both ways:
   `starting the SAT solver: could not execute external process '…'`.

#### Step 5: the recorded check of finding 3 (commits `8d4b902`, `5d4723c`)

`m10_spawncheck SIZES MODE` (`Test/M10SpawnCheck.lean`, with the testing-only `eval/m10/fix3/reserve.c`, linked into
this executable alone): reserve private writable mappings of SIZES GiB, never touched (as `forktest.py`), then start
CaDiCaL through `runSolverStaged` (the tactic's code) on PHP(3) and on a satisfiable CNF, with `posix_spawn` (`spawn`)
or `IO.Process.spawn` (`fork`, as `spawnMutant`). The solver's path is found before the reservation. Driver
`eval/m10/fix3/spawncheck.py`, output `spawncheck_oc0.txt` and `spawncheck_oc1.txt`. The machine: 31.3 GiB
(MemTotal 32790420 kB), no swap.

| reserved | VmData (kB) | setting 0, `posix_spawn` | setting 0, `IO.Process.spawn` | setting 1, both |
| --- | ---: | --- | --- | --- |
| nothing | 4,198,044 | UNSAT, SAT (the model) | UNSAT, SAT | UNSAT, SAT |
| 20 + 20 GiB | 46,141,084 | **UNSAT, SAT** | **`resource exhausted (error code: 12, not enough memory)`** while starting the SAT solver, both CNFs | UNSAT, SAT |
| 16 + 16 + 16 GiB | 54,529,692 | **UNSAT, SAT** | **the same error** | UNSAT, SAT |

Resident memory stayed at about 70 MB throughout. So the old path fails exactly as finding 3 did (the same message),
and the new one starts the solver and gets its answers, whatever the process has reserved. The setting was 0 only for
the `oc0` run (set by the owner; put back to 1 right after by Claude with `sudo`, the owner having allowed it: the plan
said to ask him for both), and is 1 now.

#### Step 6: the fresh project (`eval/m10/fix3/fresh_project.txt`, commit `dd2d975`)

Outside the repository, `lake +leanprover/lean4:v4.36.0 new mytests lib`, the requirement of `TESTING.md` with `rev`
the pushed commit `7f4ca91`, every `lake` command with `env -i HOME=… PATH=~/.elan/bin:/usr/bin:/bin`:

- `lake update SolveBySat` 4.9 s; `lake build` (the package's first build and `Mytests/Basic.lean`) **1 min 16 s**, 48
  jobs; `spawn.c` compiled by `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/clang` (from `lake build -v`);
  the package takes **120 MB** (its build 98 MB; `libSolveBySat_SolveBySat.so` 8.2 MB).
- `Mytests/Basic.lean`, the README's three quick-start goals, then `#eval` of the start record: **all three proved**
  by `lake lean` (exit status 0) and **in the editor** (the probe with `lake serve`: the three "Try these" and
  summaries); the record is `["posix_spawn"]` in both; no solver under the server at its exit.
- The README's Installation said "about a minute" and "about 89 MB" (10b's measure, before 10d-fix-2's features): now
  "a minute or two" and "about 120 MB". `TESTING.md`'s Setting up keeps its numbers (19 s, 50 s, 89 MB; only one line
  may be added there).

#### Step 7: documentation (commits `7f4ca91`, `dd2d975`)

README, Installation: a paragraph "A small C file" (it starts the solver without copying Lean's process; Lake compiles
it with the toolchain's C compiler; nothing to install). Troubleshooting, "an error while solving": the bullet for
`resource exhausted (error code: 12, …)` now says that on Linux and macOS the solver is started without copying Lean's
process (`posix_spawn`), so reserved memory does not count; what happened before (the `fork` and Linux's rule, as a
fact); and that on other systems, such as Windows, `IO.Process.spawn` is used (which does not fork there). The message
and the other bullets are kept. No Lean block changed; `readme_check.py`: 18 blocks, 5 with their messages, 0 failures.

#### Step 8: the check

- **Off-switch scripts:** all byte-identical (in `run_all`: 54 of 54 against `eval/m8b/dimacs_md5.txt`, and the 20 and
  40 of each milestone 9 script). The CNF is not touched by this change: only how the solver is started.
- **`run_all`**, compiled, detached (`Test/m10_runall.sh`): **exit status 0**, 90 min (16:37:58 to 18:08:21), tree
  `5d4723c`; end record `eval/m10/run_all_10dfix3.log`.
- **Against 10d-fix-2's record** (`python3 Test/m10_logcmp.py eval/m10/run_all_10dfix2.log
  eval/m10/run_all_10dfix3.log`): **one difference**, the new section `== Test/M10Spawn.lean` (which prints nothing
  when it passes). Every other line, the messages of the solver tests included (`M10Fix2Solver`'s
  `could not execute external process`), is the same.

#### Deviations

1. **`lakefile.toml` became `lakefile.lean`** (the plan allowed it if TOML could not express the C file: it cannot).
   Every target, option and executable is carried over as it was; `lake build` of all 24 targets succeeds.
   `Test/M10Export.lean` now reads the version from `lakefile.lean`.
2. **A failed `exec` keeps Lean's message**, `could not execute external process 'cmd'`, rather than the system's
   (`no such file or directory`): the plan asks for the system's message for errors and for every test to pass
   unchanged, and 10d-fix-2's test and the README name Lean's. Every other error (ENOMEM, EAGAIN, …) gives the system's
   message through `lean_decode_io_error`.
3. **The C file declares its own POSIX prototypes and constants** (the toolchain's `clang` has no system headers), for
   Linux and macOS only; any other system gets stubs and `IO.Process.spawn`.
4. **Where the C code is linked:** the library's static and shared libraries (`moreLinkObjs`), which is what the
   editor, `lake lean`, `lake build` and a user's project load; not the per-module shared libraries Lake uses inside
   the `SolveBySat` library itself, so no module of `SolveBySat` may run the solver while it is elaborated (none does).
   `lake env lean` without `--plugin` (interpreted) cannot run the solver at all now; every test script already gives
   the plugin (10b), and the README already advises against `lake env lean` (it is about 50 times slower).
5. **The old `runSolver`** (used only by test executables, not by the tactic) still uses `IO.Process.output`.
6. **Testing-only additions to `lakefile.lean`:** `m10_spawncheck` and its C helper `eval/m10/fix3/reserve.c`
   (step 5), not part of the library.
7. **`vm.overcommit_memory` put back to 1 by Claude** with `sudo`, with the owner's leave, rather than by the owner.
8. **The order of step 2:** the findings were written after a scratch package (outside the repository) had tried the
   three ways of linking; they were committed (`f9da56b`) before any of the package's code.
9. **README numbers:** the first build's time and size re-measured (step 6); `TESTING.md`'s own numbers left as they
   are (the plan allows one line there).

Regression: `Test/run_all.sh` (compiled) exit status 0, `eval/m10/run_all_10dfix3.log` (tree `5d4723c`); against
10d-fix-2's record only the new `Test/M10Spawn.lean` section differs; off-switch scripts byte-identical; every test that
runs the solver passes unchanged.

### 10d-fix-4: the third round's fixes, and long runs (M10_PLAN 7.8; 22 December 2026)

The follow-ups of 10d-fix-3, the README changes of the owner's third round (`TESTING.md`, findings 6 to 11), and long
runs on the owner's failed goals. On the milestone 10 machine, branch `m10`, from `9afb312` (`M10_PLAN.md` md5
`c4f9c93d…`, `eval/m10/owner/Test2.lean` md5 `7ecd968c…`, both checked).

#### Step 1: the plan (commit `435f921`)

`M10_PLAN.md`: the status line and section 7.8 as given; md5 `622ebf96af463019a2abdd656a84d69a`, ending with one
newline. CLAUDE.md's md5 line updated.

#### Step 2: the checks Q1 to Q4 (`eval/m10/fix4/checks.txt`, commit `47f1664`)

Compiled (`lake lean`), at the default limits, before any change. All four hold.

- **Q1:** Claude's proof of `my_mul_left_cancel` (finding 11), in place of the `sorry` of a copy of `Test2.lean`
  (`Q1.lean`), **compiles unchanged**; group C uses it as written.
- **Q2:** `solve_by_sat only [myNat.succ.inj]` is accepted and proves `succ m = succ n → m = n` (N = 2, minimal).
- **Q3:** `myPow.eq_1` and `myPow.eq_2` are accepted when listed (Lean makes them on demand); `only [myPow.eq_1]` proves
  `myPow a zero = succ zero` (N = 1), `only [myPow.eq_2]` its own statement.
- **Q4:** over `Test2.lean`'s lines 1 to 206 (the owner's tags in scope), the owner's call
  `solve_by_sat [mySuccAdd, myZeroAdd]` on `my_one_le_of_ne_zero`'s `succ` case, without `unfold`, proves it (N = 7,
  minimal, 16.7 to 23.2 s) with `myLeq_iff : myLeq a b ↔ ∃ c, b = myAdd a c := Iff.rfl` listed, with two lemmas proved
  by `id` (one in each direction) listed, and with either form tagged (`attribute [local solve_by_sat]`). The call
  without them (a baseline, as finding 6) still fails: no proof with at most 8 nodes, the time limit at N = 9.

Q2 and Q3 are separate files that repeat `Test2.lean`'s definitions; Q4 repeats its first 206 lines. Lean elaborates a
file's theorems in parallel, so Q4's five calls ran side by side.

#### Step 3: a bare `lake env lean` (`eval/m10/fix4/bare_lake_env_lean.txt`, commits `cc7bc97`, `3613711`)

**Before:** in a fresh project as `TESTING.md`'s Setting up says (`rev = "m10"`, then `9afb312`), `lake env lean
Mytests/Basic.lean` (the README's quick-start goal, no `--plugin`) printed only

```text
libc++abi: terminating due to uncaught exception of type lean::exception: Could not find native implementation of external declaration 'SolveBySat.spawnAvailable' (symbols 'lp_SolveBySat_SolveBySat_spawnAvailable___boxed' or 'lp_SolveBySat_SolveBySat_spawnAvailable').
For declarations from `Init`, `Std`, or `Lean`, you need to set `supportInterpreter := true` in the relevant `lean_exe` statement in your `lakefile.lean`.
```

and **Lean's process aborted** (SIGABRT, exit status 134) at the first call of the C function, with no message at the
call. The interpreter's exception is a C++ exception: Lean's `try … catch` does not see it.

**The tactic can tell, before it starts the solver:** `nativeCodeLoaded` (`Tactic.lean`) adds the constant
`_solve_by_sat_native_probe : Bool := SolveBySat.spawnAvailable ()` to a copy of the environment
(`withoutModifyingEnv`, `addAndCompile`) and evaluates it with `Environment.evalConst`, whose C++ side catches the
interpreter's exception and returns its message; the answer is kept for the process. `ensureNativeCode`, called just
before each start of the solver (the N search, a fixed N, `solve_by_sat!`'s phases, the minimality checks), ends the
call with

```text
solve_by_sat: the tactic's native code is not loaded, so it cannot start the SAT solver. This happens with a bare `lake env lean FILE`, which runs the tactic in Lean's interpreter. Run the file in the editor, with `lake build`, or with `lake lean FILE`.
(Lean's message: Could not find native implementation of external declaration 'SolveBySat.spawnAvailable' (symbols 'lp_SolveBySat_SolveBySat_spawnAvailable___boxed' or 'lp_SolveBySat_SolveBySat_spawnAvailable').)
```

(only the first line of Lean's message is kept: its second line, about `supportInterpreter`, points users the wrong
way). Two simpler forms failed first: a closed constant `spawnProbe : Bool := spawnAvailable ()` in `Solver.lean` is
evaluated when its module is loaded, and the library's own build loads the per-module shared libraries, which lack
`spawn.o` ("undefined symbol: solve_by_sat_spawn_available", the build of `SolveBySat.Tactic` failed); `evalConst` on
`spawnAvailable` itself returns a closure, whose call aborts as before. **The error, not a fall back to
`IO.Process.spawn`:** a bare `lake env lean` interprets the whole tactic, about 50 times slower than compiled (10a-2),
and the README sends users to `lake lean`; the error says so at once, and the fork that finding 3 removed does not
come back. **After** (the pushed `m10`, `e7b5598`, in the same fresh project): the message above at the call, exit
status 1, Lean survives; `lake lean` proves the goal (N = 5).

Tests (in `run_all.sh`): `Test/M10Native.lean`, compiled (the code is loaded; with the testing-only
`solve_by_sat.nativeMutant = "missing"` the error comes before any solver is started, in the N search, with a fixed N,
and in `solve_by_sat!`, where, as for other errors while solving, phase 1's error gives way to phase 2, which ends the
same way); `Test/m10_native.sh`, a real bare `lake env lean` of `Test/M10NativeBare.lean` (the error for a search and a
fixed N, then a later command still runs: exit status 0 with the guards) and its mutation check,
`Test/M10NativeBareSkip.lean` with `nativeMutant = "skip"` (the check left out): Lean aborts with the interpreter's
message, exit status 134. `Test/M10Spawn.lean` passes unchanged. No default, no CNF and no compiled behaviour changes:
compiled, the check passes once per process.

#### Step 4: the README (commit `b7363ed`)

- "What it cannot prove": the row **Constructor facts** (`succ x ≠ zero`, `succ x = succ y → x = y`; `cases` on an
  equation between constructors uses `noConfusion`, which needs a motive).
- Tips, after "Turn on `induction` …": **Your own definitions** (`unfold D`, or `unfold D at h`, or a lemma proved by
  `Iff.rfl`, listed or tagged: Q4), **Constructor facts** (prove and tag `succ x ≠ zero`; list `T.C.inj`: Q2), **A
  definition's equations** (`f.eq_1`, …: Q3). Each with a block over the README's `MyNat`, proved at N = 3, 2 and 1.
- Installation, "Run it compiled": a bare `lake env lean` does not load the native code and the call stops with an error
  before it starts the SAT solver (the sentence "about 50 times slower" is gone). Troubleshooting: an entry for the
  new message.
- `Test/Readme.lean`: the three blocks; `readme_check.py`: 21 blocks, 5 with their messages, 0 failures. Its
  `-- README.md:N` comments were stale (they named lines of an older README); each now names its block's opening
  fence.

#### Step 5: `reserve.c` and the rule (commit `ad5490c`)

`eval/m10/fix3/reserve.c` moved to `Test/c/m10_reserve.c` (`git mv`); `lakefile.lean`, `Test/M10SpawnCheck.lean` and
`eval/m10/fix3/spawncheck.py`'s docstring name the new path; `lake build m10_spawncheck` builds (the recorded check not
rerun). CLAUDE.md, standing rules: system settings are changed only by the owner, or with his leave recorded in
NOTES.md. (`vm.overcommit_memory` was 1 throughout this stage and was not touched.)

#### Step 6: the check (commit `e7b5598`)

- **Off-switch scripts:** all byte-identical (54 of 54 against `eval/m8b/dimacs_md5.txt`, and the 20 or 40 of each
  milestone 9 script).
- **`run_all`**, compiled, detached: **exit status 0**, 90 min (07:58:34 to 09:29:17), tree `ad5490c`; end record
  `eval/m10/run_all_10dfix4.log`.
- **Against 10d-fix-3's record** (`Test/m10_logcmp.py`): the new sections `Test/M10Native.lean` (silent when it
  passes) and `Test/m10_native.sh` (its two OK lines, after the empty output of the bare run), and the README check's
  count, 18 → 21 blocks (the three new tips). Nothing else.
- `m10` pushed.

#### Step 7: the long runs (7.8.2; commits `89e6ba4` to `0b304a2`)

`eval/m10/long/make_goals.py` wrote the 24 goal files (`goals/`) and `manifest.jsonl`; with `sorry` in place of each
call, all 24 compile (`sorry_check.txt`). `eval/m10/long/run.py run`, detached, ran them in the order L1 to L14, C1 to
C10, each phase one `lake lean` (compiled) under the 24 GB cap, from 09:39:54 on 22 December to 08:12:55 on
24 December: **46.5 h, no stop** (no decoder failure, internal error or error while solving; no memory kill; the
watchdog and the disk check never fired; disk free 37 to 40 GB). It committed and pushed `STATUS.md` after each goal
(25 commits). Every `exact` term offered compiles when pasted in place of the call.

- **Group L: 8 of 14 proved.** By the search, certified minimal: L1 (N = 9, 9.1 min), L4 (9, 8.2 min), L5 (9,
  16.1 min), L6 (9, 41.8 min), L14 (7, 8.6 min). By the one shot after the search's time limit (no proof with at most
  8 nodes, or 7 for L13; not certified minimal): L7 (N = 11, 1.15 h), L8 (11, 34.5 min), L13 (10, 21.5 min). No proof:
  L2, L3, L9, L11 (no proof with at most 8 nodes, then the time limit at N = 9 and at N = 11 in the one shot), L10, L12
  (at most 7; N = 8, and N = 10 in the one shot).
- **Group C: 6 of 10 proved**, C1 to C6, all minimal and fast (N = 3 to 7, 2 s to 1.8 min). C7 to C10
  (`solve_by_sat!`): no proof; in both phases no proof with at most 8 nodes (N = 8 took 22 to 44 min), then the time limit
  at N = 9.
- **Time, not memory, is the limit:** the largest SAT problem was 23.4 million clauses (L12's one shot, N = 10), the
  largest peak 7.3 GiB of the 24 GB. At N = 8 or 9 one more node multiplies the solving time by about 5 to 10.
- **Beside 7.6.5's W1 to W4:** the same outcomes for W1/L1, W2/L2 and W4/L5, but slower (L1 544 s against 138 s, L5
  968 s against 186 s), and L3 reached only N = 9 in an hour where W3 reached N = 10 in 900 s. The difference is the
  owner's tags in scope (3 to 14 constants each call): larger CNFs at each N.
- **The pinned calls of L8 and L13** list the call's own constants (the listed ones and every tagged one in scope, with
  `only`), not those the proof uses: the shorter call's check at N found no proof, and the tactic falls back as 7.6.1
  says. Why that check failed was not looked into.

#### Step 8: the report (`eval/m10/long/LONG.md`)

`eval/m10/long/report.py` writes `LONG.md` from `manifest.jsonl` and `results.jsonl` alone (without them, or with a
record missing a field, it prints why and exits 1, writing nothing): the goals, L1, L2, L3 and L5 beside W1 to W4, and
per goal each phase's end, N, time, peak memory, the step table per N (variables, clauses, encoding, solving) and the
proof (N, minimal or not, the pinned call, the `exact` term and its check). Run twice, byte-identical (md5
`505a2935…`).

#### Deviations

- **Step 3: an error, not a fall back to `IO.Process.spawn`** (the reasons are above). The check is `evalConst` on a
  constant added to a copy of the environment, kept per process; testing-only option `solve_by_sat.nativeMutant`
  (`missing`, `skip`). In `solve_by_sat!` the error ends phase 1 and phase 2 reports it again (the rule for errors
  while solving).
- **Step 4:** `Test/Readme.lean`'s `-- README.md:N` comments were all recomputed (they were stale), not only the new
  ones.
- **Step 2:** Q2 to Q4 are separate files (Q4 repeats `Test2.lean`'s lines 1 to 206); Q4's baseline call fails as
  finding 6 says, so `Q4.lean` ends with exit status 1 by design.
- **Step 5:** `spawncheck.py`'s recorded check was not rerun (only `lake build m10_spawncheck`): it needs the
  `vm.overcommit_memory` changes that the new rule reserves to the owner.
- **Step 7, the times per N:** under `lake lean` the feedback lines are messages printed when the file ends, with no
  times, so the driver takes each N's solving time from the life of its CaDiCaL process (polled every 0.1 s, matched to
  the step by its input's clause count; a solve under 0.1 s shows 0.0); this also gives exact counts. For
  `solve_by_sat!` the phases' ends are inferred from the summaries. The wall time is `lake lean`'s (Lean's start and the
  file's other declarations included).
- **Step 7, the goal files:** comment lines inside a replaced range are dropped with it; a case arm on the call's line
  is kept. The driver adds a watchdog (twice the limits plus 30 min), the disk check (15 GB) and the 96 h check, none of
  which fired; `LONG_DIR` and `--no-commit` exist only for its test in a scratch directory.
- **Step 7, small faults in the driver's records, left as they are** (no limit or result changed): a record's
  `started` field is the time the record was written, at the run's end; the last commit's message names no goal
  ("long runs,  done"), because it records only the final `STATUS.md`. My watcher of the driver matched its own command
  line with `pgrep -f` and never ended; it was stopped by its PID.

Regression: `run_all` (compiled) exit status 0, end record `eval/m10/run_all_10dfix4.log` (tree `ad5490c`), the same as
10d-fix-3's apart from the new tests and the README's 21 blocks; every off-switch script byte-identical; CNFs, the class
of proofs and every default unchanged.

### 10e-1: the last checks (24 December 2026)

The prompt `PROMPT_m10e1.md`; M10_PLAN 7.9. `M10_PLAN.md` was `622ebf96…` and `ENCODER.md` `4b0f1ad3…` before the start
(`m10` at `74ee725`).

#### Step 1: the plan

7.9 appended and the status line replaced: `M10_PLAN.md` is `10a23257…`, as given. CLAUDE.md's md5 line updated.

#### Step 2: version 1.0.0

The version is stated in two places, both now 1.0.0: `lakefile.lean` (`version := v!"1.0.0"`) and `packageVersion`
(`SolveBySat/Tactic.lean`), which the export's `c version` line and the import's error message print. They stay two:
Lake's `v!` takes a string literal, and the library cannot read the lakefile of the package it is built from. The check
that they agree existed already (`Test/M10Export.lean`, section 6). Three expected outputs of `Test/M10Export.lean` (the
header, two import errors) changed from 0.1.0 to 1.0.0, for this reason only. No other place states the package's
version: `README.md` (Exporting) says that the file has "the version", with no number; the docstrings of the export and
the import say "the package's version"; NOTES.md's older sections (10d-fix-2, 10d-fix-3) name 0.1.0 as history and stay;
`ENCODER.md` says "for `solve_by_sat` 1.0.0". The README's Installation names `rev = "main"` until 10e-2.

#### Step 3: the README tip

After "Count the nodes, …": **For a long proof, try one call with a generous `(nodes := N)`**, six lines, no Lean block.
The numbers are `LONG.md`'s: L1, L4, L5, L6 (N = 9, 8.2 to 41.8 min); L13, L8, L7 (N = 10, 11, 11; 21.5, 34.5 and
68.7 min); L12's one shot (23.4 million clauses, 7.3 GiB). `Test/Readme.lean`'s comments with the README's line numbers
are shifted by 6 after the tip. `readme_check.py`: 21 blocks, 5 with their messages, 0 failures.

#### Step 4: `ENCODER.md`'s worked example

- **`Test/Encoder.lean`** (in `run_all.sh`): section 12's two examples, verbatim (checked against `ENCODER.md` itself),
  and each without `(nodes := 4)`. First: a proof with 4 nodes; without N, at N = 4, minimal (`N < 4` excluded by the
  node bounds). Second: "no proof with at most 4 nodes exists in the class"; without N, no proof at N = 4, 5, …, 10. The
  messages are guarded, times normalised.
- **`eval/m10/encoder/Example.lean`**, output `example.txt` (about 2 s): the forest, the match pairs, the node bounds,
  the objects, the model, the decoded term, the sizes, and the answer without each family.
- **12.1, 12.2, 12.4's table, 12.5 and the "N from 4 to 10" claim hold as written.** 4 positions, 4 clauses, no built-in
  rule, no data position; `lem ▷ g0`, `hp, hr ▷ g1, g2`, `hs ▷ g3`; d = 0, 1, 1, 1; s = 4, 1, 1, 1; cs(lem) = 4; the live
  literals are exactly 12.2's. The model is 12.4's table, and no other choice of clauses at the nodes has a model
  (blocking it gives UNSAT). The labels are equal as 12.4 says, `a` and `b` differ in `idx` (`00001`, `00010`), and the
  decoded term is `lem a.succ a hp hr (hs a)`, accepted by the kernel. In the second version, leaving out family 5
  (decomposition) makes the CNF satisfiable, as does leaving out matching or the links: the conflict needs them, as 12.5
  says.
- **Sizes at N = 4:** 999 and 1,083 variables, 5,125 clauses in both, the same count in every family. Encoding 2 to 3 ms,
  solving 13 to 19 ms, the solver's start included. 12.6 is filled in, with a row per family (the names are
  `setFamily`'s); nothing else in `ENCODER.md` changed.
- **Section 7's family numbers and section 13's names** all exist in the code (`decompose`, `compileTerm`, `compileAtom`,
  `Rules`; `Vars`, `Obj`, `Layout`, `lab`, `encodeT`, `NodeBounds.compute`, `gpLive`, `clLive`; `eqUnderT`, `ltUnderT`,
  `amoLadderT`), and the SPEC sections named in 13 exist with those subjects.

#### ENCODER.md: claims to correct

Not changed here; for Claude. "Evidence" is `eval/m10/encoder/example.txt` unless a file is named.

1. **Section 7, introduction:** "The family names are those of `Encode.lean` (`setFamily`), which `verbose` and the export
   report." Neither reports them. `CNF.familyCounts` is used only by test and evaluation executables; `verbose` prints
   the N, the variables, the total of the clauses and the proof (`Tactic.lean`, `solveCore`, `logVerboseCompiled`), and
   the export's header has `c variables V clauses C` (`evalSolveBySatExport`). For the same reason, 12's introduction
   ("filled in by running the real encoder (`verbose`, and the export's counts)") is wrong for the counts per family:
   they come from `eval/m10/encoder/Example.lean`.
2. **12.3, first bullet:** "goal slots `x@α`, `y@α` at the children (each linked to the root's by the parent link)". With
   frame pruning (section 8), a child is linked only to the variables that occur at its position or below: `x` at `g1`,
   `y` at `g2`, both at `g3`. In the model, `y@1` and `x@2` are not linked, and their labels are arbitrary (`y@1` has
   `b`'s, `x@2` one of its own).
3. **12.3, third bullet:** "the slots of the inherited eigenvariables `a`, `b`, `P`, `R`, `S`, `G`. The introducer link
   makes the latter equal to the root's goal slots". Again only those that occur in the clause applied: `P`, `a` for
   `c_hp`; `R` and `a` (`b` in the second version) for `c_hr`; `S` for `c_hs`; `G` for `c_lem`, at the root. In the first
   version `b` has no clause slot with a label at all, and `G` has none at nodes 1 to 3. In the model, `P@2` (clause slot)
   has `R`'s label, because node 2 applies `c_hr`.
4. **12.3, last paragraph:** "every type is the closed `Nat`". The types of `a`, `b`, `x`, `y`, `z` are; `P`, `R` have
   `Nat → Prop`, `S` has `Nat → Nat → Prop` and `G` has `Prop`. All are closed, so the conclusion holds (0 type-template
   objects, 0 typing clauses).
5. **12.4, "groundness":** "`x@0` has the witness `succ(a)@1`". In the solver's model the true witness is `succ(z)@3`. The
   two have the same label, so a model may have either one, or both; `y@0` and `z@3` have `a`'s slot at node 0, as written.
6. **6.3:** "Ground objects and eigenvariable slots have constant labels". Ground objects do. An eigenvariable's goal slot
   is allocated free bits, like any slot (`Encode.lab`), and family 7 equates it with the constant code of (node,
   variable) under `gp(α, g)` (with 9b's `¬rs(α)`). The effect is the one described; 7.4's text says it correctly. SPEC
   5.3's table has the same wording.
7. **12.6, last row** ("answer and time") has answers and no times. It had no "measured" to replace, so it is unchanged.
   The times are above.

#### Step 5: the platform check (`eval/m10/platforms/PLATFORMS.md`)

`.github/workflows/platforms.yml`, `workflow_dispatch` with the input `rev`; tested commit `69a88da`. **Linux x86-64 (the
control), Linux arm64 and macOS arm64 pass:** the package builds with elan's toolchain in 66 to 104 s, and `lake lean`
proves the README's three quick-start goals. **Windows fails** at `lake build` of the package: Lake links one DLL per
module (`precompileModules`), `SolveBySat.Solver`'s leaves `spawn.c`'s four functions undefined (`spawn.o` is linked only
into the whole library), and a Windows DLL may not have undefined symbols. Not fixed, no Lean or C code changed (7.9,
decision 3). Two faults of the workflow showed in a first run (`run1/`) and were corrected (Deviations).

#### Step 6: the check

- **Off-switch scripts** (in `run_all`): every one byte-identical (54 of 54; 20 of 20 for 9a-4, 9b, 9a-5, 9c, 9c-2; 40 of
  40 for 9b-2).
- **`run_all`**, compiled, detached: **exit status 0**, 42 min (11:28:52 to 12:11:11), tree `69a88da`; end record
  `eval/m10/run_all_10e1.log`, each part's time and status in `run_all_10e1.log.times`.
- **Against 10d-fix-4's record** (`Test/m10_logcmp.py`): 11 lines more, all the new section `Test/Encoder.lean` (its
  heading and its ten feedback lines, one per N solved, on the standard error stream). Nothing else.

#### Deviations

- **Step 5: one commit on `main`** (`367a2fb`), with only `.github/workflows/platforms.yml`. GitHub starts a
  `workflow_dispatch` workflow only if its file is on the default branch (it answered 404). The owner chose this on
  24 December 2026. The runs used `--ref m10`, so `m10`'s version of the file. That version was corrected afterwards, and
  `main`'s was not: **in 10e-2 the merge will report a conflict in this file (added on both sides); take `m10`'s.**
- **Step 5: `macos-15` in place of `macos-14`** (also arm64): GitHub no longer runs `macos-14`. And the Windows
  installer's `-NoPrompt` was passed as a string, which it refuses. Both were faults of the workflow; all four platforms
  ran again.
- **Step 5: the package is built by name** (`lake build SolveBySat SolveBySat:shared`) after `lake build`: a fresh library
  does not import the package yet, so `lake build` alone does not build it.
- **Step 6: `run_all`'s sections ran in parallel**, through the new `Test/run_all_par.py` in place of
  `Test/m10_runall.sh`. It reads `run_all.sh` itself and runs every section, the independent ones six at a time; the
  sections whose result may depend on the machine's load (milestone 10's Lean tests, the README, the drivers' stop
  rules) run alone afterwards. The log is in `run_all.sh`'s order. The off-switch scripts were not run a second time on
  their own.
- **Step 4: `Test/Encoder.lean`** also checks that its two examples are `ENCODER.md`'s, verbatim: a change to section
  12's block must be made in both.

Regression: `run_all` (compiled) exit status 0, end record `eval/m10/run_all_10e1.log` (tree `69a88da`), the same as
10d-fix-4's apart from the new `Test/Encoder.lean`; every off-switch script byte-identical; CNFs, the class of proofs and
every default unchanged.

## End of milestone 10: the release (M10_PLAN 7.10; 24 December 2026)

- **Checks before any edit.** `git pull` on `m10`: `36bd5dc`. The library and its shared library build. md5:
  `M10_PLAN.md` `10a23257ad67…`, `SPEC.md` `c2c88bf3f70e…`, `ENCODER.md` `381b9fe47304…`, as required.
- **Plan.** The status line and amendment 7.10 were put into `M10_PLAN.md` exactly as given (taken from the prompt's
  text by a script); md5 `24314ed24a75d963bb2c48445503ad8b`, as required. Committed on `m10` (`edcada1`).
- **Documents** (`5bce7c6`): the README's installation names `v1.0.0` and its new paragraph the platforms
  (`Test/readme_check.py` 0 failures, `Test/Readme.lean` exit status 0); `TESTING.md` moved to `eval/m10/TESTING.md` (its
  old path was named only in CLAUDE.md; the README and `eval/README.md` did not name it); `CLAUDE.md` rewritten for
  `main`, from 547 lines to 106 (the stages' commands and history are here and in `git show m10-data~1:CLAUDE.md`).
- **Archive tag.** `m10-data` (annotated) on `5bce7c6`, the head of `m10`, pushed. Nothing more is committed to `m10`.
  Before the tag, in a clean worktree of that commit, the four milestone 10 reports (`FINAL.md`, `fix2/CHAINS.md`,
  `long/LONG.md`, `precompile/MEASURE.md`) regenerated byte-identically.
- **Merge.** Branch `m10-merge` from `origin/main` (`367a2fb`), `git merge --no-ff --no-commit m10-data`. One conflict, the
  expected one (`.github/workflows/platforms.yml`, added on both sides): `m10-data`'s version was taken.
  - *Kept outside `eval/`:* everything from `m10-data`; the merged tree differs from the tag there only in this file.
  - *Kept in `eval/`:* everything already on `main`, and 17 files of `eval/m10/`: `FINAL.md`, `report.py`;
    `fix2/CHAINS.md`, `fix2/chains_report.py` (the script that writes CHAINS.md; 7.10 calls it its `report.py`),
    `fix2/forktest.txt`; `long/LONG.md`, `long/report.py`; `platforms/PLATFORMS.md`; `encoder/Example.lean`,
    `encoder/example.txt`; `owner/Test1.lean`, `owner/Test2.lean`; `TESTING.md`; `fix4/checks.txt`;
    `fix3/spawncheck_oc0.txt`, `fix3/spawncheck_oc1.txt`; `run_all_10e1.log`.
  - *Fixtures:* none in `eval/m10/`. Every script and Lean file that `Test/run_all.sh` runs was searched for the files it
    reads: under `eval/` they read only milestone 8's and 9's fixtures, already on `main`; the driver's `m10-selftest`
    makes its cases itself, `Test/Encoder.lean` reads `ENCODER.md`, `Test/M10Export.lean` files under `.lake/`. The run
    below confirms it. `SPEC.md`, `ENCODER.md` and the README name no other file of `eval/m10/` by path.
  - *Removed from the merged tree* (they stay on `m10-data`): 528 files, 15.50 MB.

| path | files | size |
| --- | --- | --- |
| `eval/m10/` (files) | 29 | 1.43 MB |
| `eval/m10/fix/` | 57 | 1.07 MB |
| `eval/m10/fix2/` | 36 | 2.11 MB |
| `eval/m10/fix3/` | 2 | 0.01 MB |
| `eval/m10/fix4/` | 9 | 0.05 MB |
| `eval/m10/long/` | 173 | 1.15 MB |
| `eval/m10/pilot/` | 1 | under 0.01 MB |
| `eval/m10/platforms/` | 50 | 0.04 MB |
| `eval/m10/precompile/` | 21 | 0.15 MB |
| `eval/m10/probe/` | 9 | 0.02 MB |
| `eval/m10/runs/` | 141 | 9.47 MB |
| **total** | 528 | 15.50 MB |

  - Files over 1 MB among them:
    - `eval/m10/runs/bang/expect_full.jsonl` (1.33 MB)
    - `eval/m10/runs/bang/results.jsonl` (1.51 MB)
    - `eval/m10/runs/defaults/expect_full.jsonl` (1.23 MB)
    - `eval/m10/runs/defaults/results.jsonl` (1.50 MB)
    - `eval/m10/runs/off/results.jsonl` (1.07 MB)
  - Some kept files name removed ones in comments or as commands: `Test/M10SpawnCheck.lean` (its driver
    `eval/m10/fix3/spawncheck.py`), `Test/M10Feedback.lean` (`eval/m10/probe/lsp_probe.py`), `Test/m10c_run.py` (its
    inputs and runs), `PLATFORMS.md` (its logs). They are on the tag, and no test uses them.
- **The `report.py` files on `main`.** Each of the 18 was run without its data: each exits with code 1, says which tag
  has the data and writes nothing. Edited here (`main` only; the tags keep the earlier text):
  `eval/m10/fix2/chains_report.py` had no guard (it stopped with a traceback, before writing) and has one now;
  `eval/m10/report.py` and `eval/m10/long/report.py` already stopped, and their messages now name `m10-data`;
  `eval/report.py` (milestone 7) also stopped with a traceback, and now has a guard that names `m7-data`. With the data,
  the edited scripts still write byte-identical reports (checked in worktrees of the commit tagged `m10-data` and of
  `m7-data`). `Test/m9a1_check.py` fails reading `../m8-data` before it writes, as before.
- `eval/README.md`: the kept files and why, the tag, and the commands that regenerate milestone 10's reports on it.
- **The release record:** the standard `Test/run_all.sh` (through `Test/m10_runall.sh`, detached, nothing heavy beside it)
  on the merged tree, before the merge's commit (index tree `2607bf7e`; the log's "367a2fb (dirty)" is `main` with the
  merge staged): **exit status 0**, 90 min (15:18:05 to 16:48:06), log `eval/run_all_m10_merge.log`. Against
  `eval/m10/run_all_10e1.log` (`Test/m10_logcmp.py`): 972 lines in both, **no difference** once times and positions are
  normalized. The last line differs in what the script normalizes: the duration (90 min in sequence against 42 min with
  the sections in parallel) and the tree. No test needed a removed file. Edited after the run started, and read by no
  test: this file, `eval/README.md` and `eval/report.py`'s guard.
- **md5 on the merged tree:** `M10_PLAN.md` `24314ed24a75d963bb2c48445503ad8b`, `SPEC.md`
  `c2c88bf3f70e5ab86f84aa933ddc1dcf`, `ENCODER.md` `381b9fe47304e7599ef49e1874c86993`.
- **After the merge:** `main` is tagged `v1.0.0`; the checks made after the tag are in "After the tag", below, committed
  to `main` after it.

Regression: `Test/run_all.sh` on the merged tree, exit status 0 (`eval/run_all_m10_merge.log`), the same results as
10e-1's end record; every off-switch script byte-identical; `SolveBySat/`, the CNFs, the class of proofs and every default
unchanged.

### After the tag (24 December 2026)

- **The merge and the tag.** Pull request 5, merged with a merge commit, `9707881` (parents `367a2fb` and `92a332c`, the
  merge of `m10-data`). `main` contains every commit of `m10-data`; `eval/m10/` held only the 17 kept files; the three md5
  sums are those above; the README names `v1.0.0`. `v1.0.0` (annotated, the release notes as its message) is on `9707881`;
  the GitHub release is https://github.com/LucasAllen1701/SolveBySAT/releases/tag/v1.0.0. This subsection and the logs
  below are committed to `main` after the tag.
- **Fresh projects** on the milestone 10 machine, outside the repository, on Lean 4.36.0 (the toolchain already
  installed), each lake command under `env -i` with only `HOME` and `PATH`; the requirement and the three quick-start
  goals taken from the README at `v1.0.0`:

| project | `lake update SolveBySat` | first `lake build` (the package and the goals) | package on disk | `lake lean` | editor |
| --- | ---: | ---: | ---: | --- | --- |
| `lakefile.lean`, `@ "v1.0.0"` | 7.1 s | 76.1 s | 106 MB (build 98 MB) | 3 of 3 goals, 1.0 s | 3 of 3 goals, 1.0 s |
| `lakefile.toml`, `rev = "v1.0.0"` | 5.8 s | 76.1 s | 106 MB (build 98 MB) | 3 of 3 goals, 1.1 s | 3 of 3 goals, 1.0 s |

  "Editor" is `lake serve` driven by `eval/m10/probe/lsp_probe.py` (from `m10-data`), the time from opening the file to
  its last diagnostics. Both checked out `9707881`.
- **The platform workflow at `v1.0.0`**
  ([run 51520968789](https://github.com/LucasAllen1701/SolveBySAT/actions/runs/51520968789); logs in
  `eval/m10/platforms/v1.0.0/`): **Linux x86-64, Linux arm64 and macOS arm64 pass**, 3 of 3 goals each, the package built
  in 50, 53 and 116 s. **Windows fails as in 10e-1** and as the README says: the same link error, `spawn.c`'s four symbols
  undefined, at the build of the package (72 s).

## After the release: an AI-maintained project (28 December 2026)

The owner decided that `solve_by_sat` is an AI-maintained project, and asked Claude (in the claude.ai project) to put
the handoff and the list of work set aside in the repository:

- **`HANDOFF.md`** (new): for the next agent or person; the state at 1.0.0, how the work was done, the standing rules,
  lessons, the environment, and what next. Written from the claude.ai project's handoff note, which holds the full
  history up to the release.
- **`LATER.md`** (new): the claude.ai project's copy, updated after the release: repository paths, a suggested order,
  and the checks of 10d-fix-4 that settle two of its notes.
- **`README.md`:** a link to `ENCODER.md`, and a paragraph saying that the project is AI-maintained and that agents
  start with `HANDOFF.md`. Prose only; `Test/readme_check.py` passes.
- **`CLAUDE.md`:** start with `HANDOFF.md`; the repository is now the authority for every document.
- **`SPEC.md`:** its two references to "`LATER.md` in the claude.ai project" now point to the repository's `LATER.md`.
  Its md5 is no longer `c2c88bf3…` (M10_PLAN 7.10); nothing else changed.

No code changed, so `run_all` was not rerun. Regression: unchanged from the release record (`eval/run_all_m10_merge.log`).
