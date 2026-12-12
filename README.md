# solve_by_sat

`solve_by_sat` is a Lean 4 tactic that finds small proofs by search. You give it a goal and a list of lemmas; it looks
for a proof that introduces binders and applies lemmas and hypotheses backwards (`intro`, `apply`, `exact`,
`constructor`, `cases`, …), and returns the smallest one it finds as an ordinary Lean term, which the kernel checks.
The search is done by a SAT solver: the tactic turns "is there a proof with at most N steps?" into one SAT problem and
decodes the answer.

It is **not** a decision procedure or a simplifier: it does not compute (`2 + 2 = 4` is out of reach), does not
unfold definitions, and does not do arithmetic. It does no higher-order unification and no rewriting under binders. It
is best on short, structural proofs from a handful of lemmas, where finding the right order of `apply` steps is the
hard part.

The design, the proof class and every measurement are in [`SPEC.md`](SPEC.md).

**Contents:** [Before you use it](#before-you-use-it) · [Installation](#installation) · [Quick start](#quick-start) ·
[How a call runs](#how-a-call-runs) · [The options](#the-options) ·
[`solve_by_sat!` and classical proofs](#solve_by_sat-and-classical-proofs) · [What it can prove](#what-it-can-prove) ·
[What it cannot prove](#what-it-cannot-prove) · [Tips](#tips) · [Troubleshooting](#troubleshooting)

## Before you use it

- **It is resource-intensive.** A call runs a SAT solver as a separate program. It can keep a processor core busy for
  its whole time limit (60 s by default) and use several gigabytes of memory; it has no memory limit of its own.
  `solve_by_sat!` can take twice as long: each of its two phases has the full time limit.
- **It is not meant to stay in a file.** Every elaboration of the file runs the search again, and an edit anywhere
  above the call restarts it. Once it has found a proof, replace the call with the `exact …` term that "Try this"
  offers (or with the pinned call, when no `exact` term is offered).
- **Calls in different declarations run at the same time** and share the processor, so a call can reach its time limit
  beside others where it would succeed alone.
- **When something goes wrong:** the time limit stops a call and says how far it got; Lean's heartbeat limit stops the
  work inside Lean and says how to raise it; memory is not limited, so watch it with a long time limit. When you edit
  the file, everything a call started stops within about a second. But **if Lean's server crashes or is killed, a
  solver can keep running in the background** until its own time limit (the call's time left, plus 2 s), or with no
  limit under `(timeout := 0)`. [Troubleshooting](#troubleshooting)
  ("The computer stays busy …") says how to find such a process and stop it.

## Installation

You need **Lean 4.36.0** (the `lean-toolchain` of your project must be `leanprover/lean4:v4.36.0`). Nothing else: the
tactic uses Lean core only (no Mathlib), and the SAT solver it calls is the CaDiCaL that ships with Lean's toolchain.

Add the package to your `lakefile.toml`:

```toml
[[require]]
name = "SolveBySat"
git = "https://github.com/LucasAllen1701/SolveBySAT.git"
rev = "main"
```

or, in a `lakefile.lean`:

```
require SolveBySat from git "https://github.com/LucasAllen1701/SolveBySAT.git" @ "main"
```

Then run `lake update SolveBySat` and `lake build`. The first build of the dependency takes about a minute (it compiles
the tactic to native code) and about 89 MB of disk. In your files:

```lean
import SolveBySat
```

**Run it compiled.** The tactic runs as native code in the editor, under `lake build`, and with `lake lean FILE`. A bare
`lake env lean FILE` loads no native code and runs it in Lean's interpreter, **about 50 times slower**: use
`lake lean FILE` instead. All times in this guide are compiled, measured on a 6-core desktop (Intel Core i5-10400).

**Another SAT solver.** The tactic uses `cadical` from Lean's toolchain. To use another solver that reads DIMACS and
prints a model in the SAT competition format, set the environment variable `SOLVE_BY_SAT_SOLVER` to its path.

## Quick start

Give the lemmas it may use in brackets; hypotheses in the local context are always available.

<!-- readme: output -->
```lean
example (x y z w : Nat) (h1 : x ≤ y) (h2 : y ≤ z) (h3 : z ≤ w) : x ≤ w := by
  solve_by_sat [Nat.le_trans]
```

It tries N = 1, 2, 3, … nodes (one node is one lemma or hypothesis applied) and stops at the first N with a proof. It
offers two suggestions you can click in the editor, followed by a summary:

```text
Try these:
  [apply] solve_by_sat [Nat.le_trans] (nodes := 5)
  [apply] exact Nat.le_trans (Nat.le_trans h1 h2) h3
solve_by_sat: summary (N search up to maxNodes = 10, time limit 60 s):
  compiled in 0.00 s: 4 goal positions, 5 clauses
  N = 1: 83 variables, 274 clauses, 0.01 s, no proof
  N = 2: 216 variables, 984 clauses, 0.01 s, no proof
  N = 3: 477 variables, 3.3k clauses, 0.02 s, no proof
  N = 4: 780 variables, 6.9k clauses, 0.02 s, no proof
  N = 5: 1.1k variables, 12.1k clauses, 0.03 s, proof with 5 nodes
  the proof is minimal: no proof with fewer than 5 nodes exists in the class
  total 0.12 s
```

The `exact` term is the proof itself: paste it to make the file independent of the tactic. The pinned call
(`(nodes := 5)`) skips the search next time.

Implications, and a case analysis on a hypothesis, need no lemmas at all:

```lean
example (A B C : Prop) : (A → B) → (B → C) → A → C := by
  solve_by_sat []

example (A B : Prop) : A ∨ B → B ∨ A := by
  solve_by_sat []
```

## How a call runs

```
solve_by_sat [h₁, …] (nodes := N) (maxNodes := k) (timeout := s) (classical := b) (iffEq := b) (rewrite := b)
  (eqTrans := b) (rewriteSymbols := [c₁, …]) (rewriteLiberal := b) (rewriteMiddle := b) (cases := b) (induction := b)
  (inductionUsing := [p₁, …]) (inductionProofFields := b) (byCases := b) (byContra := b)
```

Every argument is optional, the list included (left out, it is the empty list), but those given must come in this
order.

- **N search.** Without `(nodes := N)`, the tactic reads the goal once, then builds and solves one SAT problem per N,
  from the least size a proof could have up to `maxNodes` (10). The first N with a proof gives it, and that proof is
  **minimal**: no proof in the class has fewer nodes. With `(nodes := N)`, it solves once, for any proof of at most N
  nodes, and does not minimise.
- **The time limit.** The whole call stops after `timeout` seconds (60 by default; 0 means none). The solver gets the
  time that is left. When the limit stops the search, the error says which N it reached.
- **The heartbeat limit.** Lean's `maxHeartbeats` (200000 by default) bounds the work done inside Lean: reading the goal,
  reading the solver's answer and building the proof term. With a time limit, building the SAT problems is bounded by
  the time limit only; with `(timeout := 0)` it counts against `maxHeartbeats` too. Raise the limit with
  `set_option maxHeartbeats 400000 in` before the declaration.
- **Feedback.** While the call runs, the editor shows one line per N ("N = 4: 780 variables, 6.9k clauses,
  solving…"); under `lake build` the lines go to the standard error stream. When the call ends, the summary lists each
  N with its size, time and answer. `set_option solve_by_sat.feedback false` turns both off.
- **"Try this".** On success, the pinned call (only the lemmas the proof used, the N found and the options it needed)
  and the proof as `exact …`, when that term elaborates again. `set_option solve_by_sat.suggest false` turns them off.
- **Cancellation.** Editing the file at or above a running call cancels it, and everything the call started stops
  within about a second: the SAT problem being built, the solver (it is killed), and the checks after a proof. Calls in
  different declarations run at the same time and share the processor.

How long it takes depends on the size of the SAT problem, which grows with N and with the number of lemmas. Most of the
examples in this guide take well under a second. Building a SAT problem takes about half a second per million clauses;
a problem of 10 million clauses (a case split on a proposition at N = 7, for example) takes about 15 s to build and
solve.

## The options

Set an option for one call with `(name := value)`, or for a file or a declaration with `set_option solve_by_sat.name
value`. The costs are clause counts at N = 5, against the same goals without the option (SPEC.md 7.6); a larger SAT
problem takes longer to build and to solve.

| Option | Default | What it does | Cost |
| --- | --- | --- | --- |
| `nodes` | (search) | look for a proof of at most N nodes, once, instead of searching (call only) | — |
| `maxNodes` | 10 | the largest N the search tries | — |
| `timeout` | 60 | the time limit of the whole call, in seconds; 0: none | — |
| `classical` | false | turns on `byCases` and `byContra` | see those |
| `iffEq` | **true** | a lemma `A ↔ B` can also be used as the equations `A = B` and `B = A` | small |
| `rewrite` | **true** | rewriting with equations at the positions of the goal that need it (`rw`, `congrArg`, `Eq.trans`) | about 4.5 times on goals with equations |
| `eqTrans` | true | with `rewrite`, chains of equations (`Eq.trans`) | — |
| `rewriteSymbols` | automatic | with `rewrite`, the symbols whose occurrences may be rewritten, in place of the symbols of the equations' sides | — |
| `rewriteMiddle` | false | with `rewrite`, also rewriting with equations whose side is a variable (a case hypothesis `a = b`, for example) | about 3.9 times |
| `rewriteLiberal` | false | with `rewrite`, rewriting at every position | about 6.6 times |
| `cases` | **true** | case analysis on hypotheses `A ∨ B`, `∃ x, P x` and `False` (`cases`, `obtain`) | 1.07 times; 1.6 times on goals with such hypotheses |
| `induction` | false | induction or case analysis on a variable of a simple inductive type (`Nat`, `List α`, `Bool`, structures) | about 1.9 times |
| `inductionUsing` | `[]` | with `induction`, other induction principles, such as `Nat.strongRecOn` | about 1.02 times |
| `inductionProofFields` | follows `induction` | with `induction`, also types with proof fields, such as `Fin n` and subtypes | about 1.01 times |
| `byCases` | false | case splits `p ∨ ¬p` on the propositions of the problem: the goal, the hypotheses and the lemmas (`Classical.em`); **classical** | see below |
| `byContra` | false | proof by contradiction (`Classical.byContradiction`); **classical** | see below |

`byCases` and `byContra` together cost about 3.5 times, and they compound: on `(A ∨ B) ∨ C → C ∨ B ∨ A` they take the
problem from 148 thousand to 4.4 million clauses. Turn them on only for goals that need them.

The defaults (`iffEq`, `rewrite` and `cases` on) are constructive: their proofs use at most the axiom `propext`. On
the project's test suite they lost no proof and gained four against every option off, but raise the work on some goals
that do not need them, by up to 12.6 times.

Other options, set with `set_option` only: `feedback` and `suggest` (above), `verbose` (reports what the tactic read from
the goal and the lemmas, what each option added, and the proof found), `rewriteTrim` (true: leaves out rewriting rules
that another clause already gives), and `nodeBounds`, `exclusivePairs` (true: two reductions of the SAT problem that
keep every proof). Options named `…Mutant`, `inductionRaw`, `rewriteMiddleVersion`, `checkBounds` and `outcomeLog` are
for testing the tactic.

For example, induction is off by default, so turn it on for a goal that needs it:

```lean
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n := by
  solve_by_sat [] (induction := true)
```

## `solve_by_sat!` and classical proofs

`solve_by_sat!` takes the same arguments and runs in two phases: the call as given, then, if that finds no proof, the
same call with `rewriteMiddle`, `induction` and `inductionProofFields` turned on. Each phase has the full time limit,
and the message says which phase found the proof.

```lean
example (P : Nat → Prop) (h0 : P 0) (hs : ∀ k, P k → P (k + 1)) : ∀ n, P n := by
  solve_by_sat! []
```

Neither tactic uses classical reasoning unless you ask. `(classical := true)` turns on `byCases` and `byContra`, and the
proof may then depend on `Classical.choice`. `#print axioms` shows what a proof uses:

```lean
theorem not_not_elim (A : Prop) : ¬¬A → A := by
  solve_by_sat [] (classical := true)
```

It offers the pinned call `solve_by_sat [] (nodes := 4) (byContra := true)` (only the option the proof used) and the
term `exact fun a => Classical.byContradiction fun x => a fun a => x a`; the summary ends with "classical: byCases or
byContra is on, so the proof may depend on `Classical.choice`".

<!-- readme: output -->
```lean
#print axioms not_not_elim
```

```text
'not_not_elim' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A proof with the defaults uses `propext` at most; this one uses no axiom:

```lean
theorem or_swap (A B : Prop) : A ∨ B → B ∨ A := by
  solve_by_sat [] (nodes := 5)
```

<!-- readme: output -->
```lean
#print axioms or_swap
```

```text
'or_swap' does not depend on any axioms
```

## What it can prove

A proof in the class is a tree: at each node, introduce the binders of the goal, then apply a lemma, a hypothesis or a
rule (`And.intro`, `Or.inl`, `Exists.intro`, …) whose conclusion equals the goal after filling in its arguments, and
prove its premises below. The arguments must appear somewhere in the proof (or be built from data constants you list,
such as `Nat.zero`). Equality is syntactic: up to bound variable names and universe levels, nothing is unfolded.
Every example below runs with the defaults unless it says otherwise.

```lean
-- a quantified hypothesis
example (P Q : Nat → Prop) (h : ∀ y, P y → Q y) (a : Nat) (ha : P a) : Q a := by
  solve_by_sat []

-- reflexivity, from a lemma
example (n : Nat) : n ≤ n := by
  solve_by_sat [Nat.le_refl]

-- connectives in the goal, and projections of a hypothesis
example (A B C : Prop) (h : A ∧ B) (c : C) : B ∧ C := by
  solve_by_sat []

-- an existential whose witness is forced by a hypothesis
example (a b : Nat) (h : a ≤ b) : ∃ x, x ≤ b := by
  solve_by_sat []

-- a witness built from a listed data constant
example : ∃ n : Nat, n ≤ n := by
  solve_by_sat [Nat.le_refl, Nat.zero]

-- a lemma `A ↔ B` used as an equation (iffEq)
example (a b : Nat) : (¬ a ≤ b) = (b < a) := by
  solve_by_sat [Nat.not_le]

-- a rewriting step under a function (rewrite)
example (a : Nat) : Nat.succ (a + 0) = Nat.succ a := by
  solve_by_sat [Nat.add_zero]

-- case analysis on an ∃ hypothesis, and on False (cases)
example (P Q : Nat → Prop) : (∃ x, P x ∧ Q x) → ∃ x, P x := by
  solve_by_sat []

example (A B : Prop) : A → ¬A → B := by
  solve_by_sat []

-- strong induction, a listed principle (induction, inductionUsing)
example (P : Nat → Prop) (hs : ∀ n, (∀ m, m < n → P m) → P n) : ∀ n, P n := by
  solve_by_sat [] (induction := true) (inductionUsing := [Nat.strongRecOn])

-- a proof field: `i : Fin n` is `⟨v, h⟩` with `h : v < n` (induction, with its proof fields)
example (n : Nat) (Q : Fin n → Prop) (hq : ∀ (v : Nat) (h : v < n), Q ⟨v, h⟩) : ∀ i, Q i := by
  solve_by_sat [] (induction := true)

-- a case split on a proposition (byCases: classical)
example (A B : Prop) : (A → B) → (¬A → B) → B := by
  solve_by_sat [] (byCases := true)
```

## What it cannot prove

| What | Example | Why |
| --- | --- | --- |
| Computation | `2 + 2 = 4`, `n + 1 = Nat.succ n`, anything `decide` or `omega` proves | it never computes or unfolds; only `¬`, `≠`, `≥` and `>` are unfolded |
| Numerals against constructors | `∃ n, Nat.succ n = 1` | `1` is a numeral, not `Nat.succ 0` |
| Rewriting under binders | inside `fun`, `∀` or `∃` (what `simp` does) | that is higher-order |
| Rewriting a `Decidable` position | `p` inside `if p then … else …` or `decide p` | the instance depends on `p` |
| Higher-order unification | `congrArg` as a lemma, a function witness that is then applied | the unification is first-order |
| Induction on indexed families | `induction h` for `h : x ≤ y`; types with function fields; mutual and nested types | only simple inductive types are candidates |
| Principles with richer motives | `Nat.le_induction`, recursors of matchers | the motive must be `fun x => …` of one variable |
| Case splits needing a choice | `by_cases` on `P ?n`, where `?n` is still to be found | the candidates are the propositions of the problem |
| Definitional typing, type classes | a value whose type is only definitionally right; an instance found by type class resolution | types and instances are compared syntactically |
| Lemma reuse | a sub-proof needed twice | proofs are trees: it is counted twice (there is no `have`) |
| Large problems | many lemmas, or large N | the SAT problem grows quadratically with the lemmas: 9 lemmas at N = 12 is 4.2 million clauses; in milestone 8's evaluation, without rewriting, an estimated 13% of real goals needed more than 2.5 GB of memory at N ≤ 10 |

A constant that is not a lemma or a data constant (a type such as `Nat`, or `Or.elim`, `congrArg`, `Nat.rec`, whose
conclusion is a bare variable or needs a motive) is rejected with the reason; `cases`, `rewrite` and `induction` make
their uses for you.

## Tips

- **Replace the call by its `exact` term** once it has found a proof (or by the pinned call that "Try this" offers, when
  no `exact` term is offered): every elaboration of the file runs the search again, and an edit above the call restarts
  it. With the `exact` term, nothing is searched; with the pinned call, the next elaboration is a single solve.
- **Keep the list short.** The SAT problem grows with the square of the number of lemmas. List the few lemmas the proof
  needs; the local hypotheses are always available.
- **Turn on `induction` only when the goal needs it** (a `∀ n : Nat, …` or `∀ l : List α, …` goal that no hypothesis
  gives directly). It makes every goal with such a variable larger. `solve_by_sat!` tries it for you after the defaults
  fail.
- **To split on any proposition,** do the split yourself with `Classical.em` and `cases`, then call the tactic in each
  case. This is often much cheaper than `byCases`:

  ```lean
  example (p q : Prop) (h1 : p → q) (h2 : ¬p → q) : q := by
    have h := Classical.em p
    cases h with
    | inl hp => solve_by_sat []
    | inr hnp => solve_by_sat []
  ```

- **For a proof by contradiction,** core Lean has no `by_contra`: use `apply Classical.byContradiction`, then `intro`:

  ```lean
  example (A B : Prop) (h : ¬B → ¬A) (a : A) : B := by
    apply Classical.byContradiction
    intro hnb
    solve_by_sat []
  ```

- **`set_option solve_by_sat.verbose true in`** before the declaration shows what the tactic made of each hypothesis and
  lemma (and why one was left out), what each option added, and the proof found.

## Troubleshooting

**`solve_by_sat: no proof with at most 10 nodes exists in the class`**

This is certain: every N up to `maxNodes` was answered "no proof". Either the proof is larger (raise `maxNodes`), or
it needs a lemma you did not list, an option that is off (try `solve_by_sat!`, or `(classical := true)`), or something
outside the class ([What it cannot prove](#what-it-cannot-prove)).

<!-- readme: fails -->
```lean
example : 2 + 2 = 4 := by
  solve_by_sat []
```

```text
solve_by_sat: no proof with at most 10 nodes exists in the class
solve_by_sat: summary (N search up to maxNodes = 10, time limit 60 s):
  compiled in 0.00 s: 5 goal positions, 4 clauses
  N = 1: 28 variables, 99 clauses, 0.01 s, no proof
  N = 2: 163 variables, 604 clauses, 0.01 s, no proof
  N = 3: 375 variables, 1.9k clauses, 0.02 s, no proof
  N = 4: 618 variables, 3.8k clauses, 0.02 s, no proof
  N = 5: 889 variables, 6.1k clauses, 0.02 s, no proof
  N = 6: 1.1k variables, 9.0k clauses, 0.02 s, no proof
  N = 7: 1.5k variables, 12.5k clauses, 0.03 s, no proof
  N = 8: 1.9k variables, 16.5k clauses, 0.05 s, no proof
  N = 9: 2.3k variables, 21.2k clauses, 0.08 s, no proof
  N = 10: 2.7k variables, 26.6k clauses, 0.08 s, no proof
  total 0.40 s
```

With `(nodes := N)`, the same message means no proof of at most N nodes.

**`solve_by_sat: no proof with at most 6 nodes; stopped at N = 7 after 60.01 s`**

The time limit stopped the search; nothing is known about N = 7 and above. Allow more time with `(timeout := 300)`
(or `0` for none), list fewer lemmas, or turn off options the goal does not need. A longer limit also lets the SAT
problem grow: in the project's evaluation, some calls passed 20 GB of memory after two to three minutes, so watch
memory with `(timeout := 300)` or `0`.

**`solve_by_sat: ran out of heartbeats at N = 2, while encoding; …`**

Lean's `maxHeartbeats` stopped the call; the message says at which N and while doing what (compiling, encoding,
solving or decoding), and how large the SAT problem was. Raise the limit with `set_option maxHeartbeats 400000 in`
before the declaration (0: no limit), or reduce the problem as above. With a time limit (the default), building the
SAT problems does not count against `maxHeartbeats`; with `(timeout := 0)` it does.

**`solve_by_sat: Nat is a type former (its result type is a Sort), neither a proof nor a data constant`**

A constant in the list does not fit the class; the message gives the reason. Remove it. A local hypothesis that does
not fit is ignored instead; `verbose` lists those.

<!-- readme: fails -->
```lean
example (n : Nat) : n ≤ n := by
  solve_by_sat [Nat.le_refl, Nat]
```

```text
solve_by_sat: Nat is a type former (its result type is a Sort), neither a proof nor a data constant
```

**`solve_by_sat!: no proof in either phase.`** Each phase's reason follows, as above.

**`SAT solver 'cadical' exited with code …`** or **`SAT solver '…': …`**

The solver could not be run. Check that Lean's toolchain has `bin/cadical` (it ships with Lean 4.36.0), or set
`SOLVE_BY_SAT_SOLVER` to a solver's path.

**`solve_by_sat: decoder failed on a satisfiable CNF (bug)`** or **`solve_by_sat: internal: …`**

A bug in the tactic, not in your goal. Please report it with the goal, the list and the options.

**The computer stays busy after an edit, or after the editor was closed**

After an edit, everything a call started stops within about a second, but the edit restarts every call below it, and
calls in other declarations go on. A Lean process may also keep the memory of a large call for a while after it ends.
If Lean's server crashed or was killed (or the editor was closed abruptly) while a call ran, its SAT solver can keep
running in the background until its own time limit (the call's time left, plus 2 s), or with no limit under
`(timeout := 0)`. To find such a process and stop it:

```sh
pgrep -a cadical      # lists the solver processes, each with its process id
kill <pid>            # stops one of them
```

To stop everything a file's calls are doing, restart Lean's server for the file (in VS Code, the Lean 4 extension's
"Restart File" command, or "Restart Server" for every file).

**It is slow.** Look at the summary: the sizes show which N got large. Give `(nodes := N)` if you know the size, lower
`maxNodes`, shorten the list, or turn off `rewrite` (`(rewrite := false)`) on a goal with no equations. Make sure the
tactic runs compiled ([Installation](#installation)).
