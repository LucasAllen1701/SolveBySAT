# Solve By SAT: work kept for later

Lucas Allen and Claude · 4 December 2026; updated 28 December 2026, after the release of 1.0.0

**Status:** each item below was set aside by the owner's decisions of 4, 15, 21 and 24 December 2026, outside the scope
of 1.0.0. This note records what each item is, why it was set aside, and when to come back to it. Plans, amendments
and stage names cited here (M8_PLAN, M9_PLAN, M9_DESIGN, M10_PLAN, NOTES.md) are in the repository's root.

**Suggested order** (see also `HANDOFF.md` section 7):

1. Windows, for 1.0.1 (section 8).
2. Unfolding definitions, chosen by the solver (section 6).
3. Computation chosen by the solver (section 5), a rewrite-only search (section 4) and native rewrite nodes (section 1),
   with one shared design.
4. Constructor facts (section 7).
5. The lazy option, as a separate project (section 2).
6. The smaller items of section 3, as the need arises.

## 1. Route 3B: native rewrite nodes (formerly stage 9d)

**What it is.** A rewrite node lets the solver choose which subterm of the current goal to rewrite, and with which equation. That instance is a candidate choice, like groundness. The motive abstracts the rewritten occurrences, and the decoder builds it from the model. The design is `M9_DESIGN.md` section 6.8, "Route 3B: native rewrite nodes".

**How it differs from what was built.** Milestone 9 rewrites by route 3A: substitution and congruence rules, made per use at compile time and selected on rewriting paths (M9_DESIGN 6.4 and 6.5, and the middle variant). A rewrite at depth d costs about d + 1 nodes. Route 3B would cost one node per rewrite.

**What it costs.**

- **Twins.** Every target object needs a twin for each rewrite slot. Twins join decomposition, the largest family of clauses, so a pool of R rewrite slots costs about R times the size of a target.
- **The decoder** must build the motive from the positions the model rewrote. The encoding has no congruence closure, so `kabstract` on every occurrence would be unsound.
- **Chains.** A later rewrite's twins must be built over an earlier rewrite's.
- **A Python prototype comes first,** as for the original encoding.

**Why it was set aside.** Through 9c, rewriting proofs failed mostly on solver time and memory, not on node count. In 9a-3, 60% of the rewriting runs ended at a limit. In 9a-5, with `typed` selection, every proof was found at the same N as with liberal selection. 9b-2 covers what the owner wanted from family 1 (proof by contradiction and case splits on a proposition).

**When to come back to it.** If later use shows that the node cost of rewriting is what blocks proofs. The signs would be:

- goals whose hand proofs exceed N mainly through congruence chains;
- certified "no proof ≤ N" answers on goals that `rw` closes in one step deep inside a term.

The owner's testing in 10d gave such signs: his `rw` chains of 4 and more steps were beyond one call at the default limit (`eval/m10/TESTING.md` findings 4 and 9; the long runs of M10_PLAN 7.8.2, `eval/m10/long/LONG.md`). See also section 4.

## 2. The lazy (incremental) option: a separate project

**What it is.** Solve with most decomposition and groundness clauses left out, check the model, add the violated clauses, and repeat, as SMT solvers do for congruence. It would be a user option alongside the one-shot mode, not a replacement (M8_PLAN 4.2; SPEC 9.4, open direction 2).

**The decision.** The owner decided on 4 December 2026 that it becomes a separate project, built on this one now that it has shipped. Its starting points are:

- milestone 8's measurements of where the clauses are (SPEC 7.5);
- R1's node bounds;
- the evaluation harness of milestones 7 to 10;
- milestone 10's long runs (SPEC 9.8), which show that solving, not building the CNF, is the bottleneck on long proofs.

## 3. Smaller items, optional

- **Types with function fields and reflexive types,** for `induction` (M9_PLAN 6.9). These are left out because a field must be data.
- **Induction on indexed families** (`induction h` for `h : x ≤ y`; M9_DESIGN 5.3).
- **Higher-order lemmas** such as `List.mem_map`, where a clause variable is applied to an argument (SPEC 2.4).
- **Principles whose motive takes more than one argument,** such as `Nat.le_induction`. 9c-2's shape test rejects these (M9_PLAN 6.10).
- **Case-split candidates with clause variables** (M9_PLAN 6.12). 9b-2's `byCases` splits only on propositions of the problem that contain no clause variable. Allowing clause variables would let the solver also choose their values, at the cost of groundness work for every candidate (M9_DESIGN 4.1).
- **A cheaper placement of `byContra`'s rules** (M9_PLAN 6.14). 9b-2 makes a contradiction rule for every goal position, including those created by `byCases`'s hypotheses `¬p`. So the two options compound: in `m9b_nested`, 6 goal positions became 49, and the CNF grew 30 times. Restricting the rules to the problem's own goal positions would cut this, but it narrows the class, so it would be a stated choice measured against 9b-2's benchmark.
- **A written correctness proof** of the encoding (SPEC 6.11 is an argument; SPEC 9.4, open direction 3).
- **A tighter universe-level domain** (M8_PLAN 3.6.2, R4, set aside in milestone 8).
- **A limit on simultaneous calls** (M10_PLAN 7.5, 12 December 2026). Lean elaborates the proofs of separate declarations in parallel, so several `solve_by_sat` calls in one file run at once and share the processor, and each call's time limit is real time. A limit in the process (for example, one solver at a time, the others waiting) would make each call's time more predictable, but a waiting call would use up its time limit while it waits, unless the limit is changed to count only its own running time. The owner chose to document the behaviour for 1.0.0. Come back to it if users report calls failing at the limit only when other calls run beside them.
- **Tying the solver's life to Lean's server.** If the server dies abruptly, a running solver outlives it until its own `-t` limit (none under `(timeout := 0)`; M10_PLAN 7.5). There is no portable way to make a child process die with its parent; on Linux, `prctl(PR_SET_PDEATHSIG)` (for example through `setpriv --pdeathsig`) would do it. Come back to it if leftover solvers are reported in practice.

## 4. Answers as `rw [...]`: a rewrite-only search (the owner, 15 December 2026)

**What it is.** A version of the tactic that looks only for a chain of rewrites of length at most N that closes the goal, reduced to SAT as the tactic is, and answers with "Try this: `rw [e₁, …, eₖ]`". The owner proposed it during 10d, from finding 4: his own proofs were `rw` chains that one call could not find.

**The design problems** (Claude's reading, 15 December 2026):

- **One position against every occurrence.** The tactic's rewriting rules (M9_DESIGN 6.4, route 3A) rewrite one position, with a motive fixed when the rules are made. `rw [e]` rewrites every occurrence of the instantiated left side. A translation needs explicit instances (`rw [myAddSucc n y]`) and a choice of occurrences: core Lean's `rw` may take an occurrences setting (to be checked against the toolchain), or `conv` does.
- **Not every proof is a chain.** A proof found today can rewrite both sides, use transitivity in a tree, or rewrite under congruence. A search for chains only is a narrower class with an encoding of its own: a sequence of goal positions, each the previous one with one rewrite, ending in `Eq.refl` (or `rw`'s closing `rfl`).
- **It is close to route 3B** (section 1): a chain whose rewrite positions the solver chooses is what 3B's rewrite nodes are, and it would cost one node per rewrite instead of about d + 1.
- **It must be measured** against the default tactic on the benchmarks and the owner's examples (`myAddAssoc`, `myMulSucc`; `eval/m10/owner/`).

**A cheaper first step.** When an ordinary proof happens to be a chain of rewrites, the decoder also offers `rw [...]` as a third suggestion, kept only if it elaborates again and closes the goal (the test of M10_PLAN 2.8). It needs no new encoding.

**Why it was set aside.** The owner's decision (15 December 2026): after 1.0.0 ships.

**When to come back to it.** Now that 1.0.0 has shipped: the cheaper first step first, then a design for the chain search, with a Python prototype, before any Lean code.

## 5. Computation in the class, chosen by the solver (the owner, 21 December 2026)

**What it is.** Proofs that need Lean's computation: unfolding a definition (δ), reducing a pattern match or recursor applied to a constructor (ι), and β. Today the tactic's equality is syntactic (README, "What it cannot prove", row "Computation"). The owner's third round of testing (`eval/m10/TESTING.md` finding 7, `eval/m10/owner/Test2.lean`) found goals that `rfl` closes and the tactic does not: `myPowZero`, `myPowSucc`, `my_pow_one`, `my_pow_two`, and the `zero` case of `my_mul_pow`. The `succ` case of `my_one_pow` needs a rewrite by the induction hypothesis, then computation.

**The owner's idea.** The solver performs computation non-deterministically: it chooses which reduction steps to take, and where, as it now chooses rewrites. The computations are bounded, like the proofs.

**Claude's notes** (21 December 2026):

- **A reduction step needs no proof term.** The kernel checks definitional equality itself, so a step is carried by `Eq.refl` or by the type of an unchanged proof. A step could therefore cost no node, only a variable in a separate budget of steps. A rewrite with a definition's equation lemma (`f.eq_1`, …) through route 3A costs about d + 1 nodes.
- **What the solver chooses:** at a position, unfold a constant, or reduce a match on a constructor. These are choices of position and step, like route 3B's rewrite slots (section 1). Each result is a new term built from templates of the definition's equations, so section 1's decomposition cost applies.
- **Steps at the level of the equations.** Recursive definitions compile to `brecOn` or `WellFounded.fix`. Steps should follow the equation lemmas, as `simp [f]` does, not the compiled recursor.
- **Soundness is easy, termination is not.** The kernel checks every conversion; the decoder must give a term whose type matches the goal up to definitional equality. But computation need not terminate (well-founded recursion), and the kernel's check can be slow (large unary numbers), so steps need a bound.
- **A cheap first step,** set aside for 1.0.0 by the owner (21 December 2026): try `rfl` on the goal, with a small budget, before building any SAT problem, and offer `rfl` as "Try this". It would close five of finding 7's goals. It does not help where a rewrite must come before the computation.

**When to come back to it.** With sections 1, 4 and 6: all four let the solver choose steps on terms, and should share one design, with a Python prototype first. SPEC 9.4 lists it among the open directions.

## 6. Unfolding definitions, chosen by the solver (the owner, 21 December 2026)

**What it is.** A definition whose value is a proposition, such as `def myLeq (a b : ℕ) := ∃ c, b = myAdd a c`, unfolded where a proof needs it. In the owner's third round (`eval/m10/TESTING.md` finding 6), the tactic could not see the `∃` under `myLeq`, so `Exists.intro` (and elimination on a hypothesis `s : myLeq x y`) did not apply. The workaround is `unfold myLeq` before the call.

**The owner's decision** (21 December 2026): the solver unfolds non-deterministically, not as a step before compiling; after 1.0.0.

**Why non-deterministically** (Claude's reading). Unfolding everywhere before compiling loses proofs that use lemmas stated with the definition. In `Test2.lean`, the tagged `my_one_le_of_ne_zero` has the head `myLeq (succ zero) a`, which no longer matches an unfolded goal. Letting the solver choose keeps both forms.

**A likely encoding** (Claude, not yet checked). For a non-recursive Prop definition `D x̄ := B`, add two clauses, as an `↔` lemma's split paths are added, with identity proofs:

- head `D x̄`, premise `B`, to prove a folded goal from its body;
- `D x̄ → B`, to use a folded hypothesis, with 9b's elimination when `B` is an `∃` or `∨`.

Each costs about what a lemma does, and stays first order while `B` is in the class. It is a special case of section 5, restricted to non-recursive Prop definitions and much cheaper, so it could come first. A user can do it today by proving and tagging these two lemmas (each proved by `id`), or an `↔` lemma proved by `Iff.rfl`; 10d-fix-4's check Q4 showed that this works (`eval/m10/fix4/checks.txt`).

**When to come back to it.** First among sections 5 and 6.

## 7. Constructor facts: disjointness and injectivity (the owner, 21 December 2026, as Claude recommended)

**What it is.** The facts `cases h` gets from `noConfusion`: distinct constructors are different (`succ x ≠ zero`), and a constructor is injective (`succ x = succ y → x = y`). The owner's third round (`eval/m10/TESTING.md` finding 8) needed both: `mySuccNeqZero` and `mySuccInj` could not be proved by the tactic, and later proofs used them as tagged lemmas. The tactic cannot use `noConfusion` (it needs a motive), and `cases` on an equation is case analysis on an indexed family.

**The feature.** For the constructors of the inductive types in the problem, the tactic adds the facts itself: injectivity from Lean's `C.inj`, and `C x̄ = D ȳ → False` for distinct constructors `C` and `D`, proved by `noConfusion`. These are new clauses, so it is an encoding change: an argument, tests, and a measurement of the cost (one clause per constructor pair, for every type in the problem; many types have many constructors, so it may need a switch or a selection, like rewriting's).

**In 1.0.0:** a row in the README's "What it cannot prove" and a tip: tag your own `succ x ≠ zero`, and list `T.C.inj` (10d-fix-4's check Q2 showed that it is accepted).

**When to come back to it.** After the items above, or when users ask for it.

## 8. Windows (for 1.0.1; the owner, 24 December 2026, M10_PLAN 7.9 decision 3)

**What happens.** The platform check (`eval/m10/platforms/PLATFORMS.md`, and again at `v1.0.0` in `eval/m10/platforms/v1.0.0/`) passes on Linux x86-64, Linux arm64 and macOS arm64, and fails on Windows x86-64 at `lake build` of the package: `ld.lld: error: undefined symbol: solve_by_sat_spawn_available` (and the three other C functions), linking `SolveBySat.Solver`'s own DLL. With `precompileModules`, Lake links one shared library per module; `spawn.c`'s object file goes only into the whole library (`moreLinkObjs`, 10d-fix-3). Linux and macOS allow undefined symbols in a shared library; a Windows DLL does not. Before 10d-fix-3 there was no C file, but Windows was never tested.

**Likely fixes** (unchecked): link `spawn.c`'s object into the per-module shared library of `SolveBySat.Solver` too (if Lake 5.0.0 allows it per module), or keep the `@[extern]` declarations out of the Windows build, since Windows uses `IO.Process.spawn` anyway. Then the platform workflow again, and a run of the tactic on Windows (the solver's path, `cadical.exe`, temporary files, cancellation). The version becomes 1.0.1 in `lakefile.lean` and `packageVersion`, and the README's platform paragraph changes.

**1.0.0** says that Windows is not yet supported.
