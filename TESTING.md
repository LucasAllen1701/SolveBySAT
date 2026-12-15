# Testing `solve_by_sat` (milestone 10, stage 10d)

This file is for the owner's testing (M10_PLAN 5). You try the tactic on goals of your own, from `README.md` alone, and
write each finding below. Claude reads them and proposes the fixes (stage 10d-fix).

## Setting up

Until the merge (10e) the milestone 10 features are only on branch `m10`, so the project must require `rev = "m10"`,
not `"main"`.

1. Make a fresh Lake project outside this repository, on Lean 4.36.0:

   ```sh
   lake +leanprover/lean4:v4.36.0 new mytests lib
   cd mytests
   ```

   Its `lean-toolchain` must read `leanprover/lean4:v4.36.0`.

2. Add the package to its `lakefile.toml` (the README's Installation, with only `rev` changed):

   ```toml
   [[require]]
   name = "SolveBySat"
   git = "https://github.com/LucasAllen1701/SolveBySAT.git"
   rev = "m10"
   ```

   or, in a `lakefile.lean`:

   ```
   require SolveBySat from git "https://github.com/LucasAllen1701/SolveBySAT.git" @ "m10"
   ```

3. Run `lake update SolveBySat`, then `lake build`. On the milestone 10 machine (Intel Core i5-10400) the update took
   19 s and the first build 50 s; the package took 89 MB of disk.

4. Write your goals in files of the project that start with `import SolveBySat`, for example `Mytests/Basic.lean`.
   Open them in the editor, or run `lake lean Mytests/Basic.lean`. Do not use a bare `lake env lean`: it runs the
   tactic interpreted, about 50 times slower.

To pick up a fix later, run `lake update SolveBySat` again, then `lake build`.

## What to test

Anything, from `README.md` alone. Some places to start:

- goals from your own mathematics;
- the options;
- `solve_by_sat!`;
- `(classical := true)`;
- the "Try this" suggestions;
- the messages;
- editing the file while a call runs.

## How to write a finding

One finding per heading, numbered: `## 1. …`, `## 2. …`, under **Findings** below. Each has:

- the goal and the call, as Lean code (with its `import` and anything else it needs, so that it can be run as is);
- what you expected, and what happened;
- the messages, copied;
- optionally, the machine and the time it took.

For example, the form (not a real finding):

````markdown
## 1. A short title

```lean
example … := by
  solve_by_sat [...]
```

Expected: …

Happened: …

Messages:

```
…
```
````

## Kinds

You need not sort the findings. Claude sorts each one as a bug, a confusing message or document, a limitation of the
class (stated in the guide or not), or a wish (M10_PLAN 5). Bugs and confusing messages or documents are fixed in
10d-fix, each with a regression test; a wish goes to `LATER.md` unless you want it in 1.0.0.

## Findings

Test machine: AMD Ryzen 7 7800X3D (8 cores, 16 threads, up to 5.05 GHz), 30 GiB of memory, 2 GiB of swap, NVMe disk.
It is faster than the milestone 10 machine, so times here are shorter than a user on slower hardware would see.

## 1. No `exact …` suggestion in an `induction` case

```lean
import SolveBySat

inductive myNat where
| zero : myNat
| succ : myNat → myNat

notation "ℕ" => myNat

open myNat

def myAdd : ℕ → ℕ → ℕ
| zero,   y => y
| succ x, y => succ (myAdd x y)

theorem myZeroAdd (x : ℕ) : myAdd zero x = x := rfl
theorem mySuccAdd (x y : ℕ) : myAdd (succ x) y = succ (myAdd x y) := rfl

theorem myAddZero' (x : ℕ) : myAdd x zero = x := by
  induction x with
  | zero   => exact myZeroAdd zero
  | succ n => solve_by_sat [mySuccAdd] (nodes := 4)
```

(Trimmed from a longer file; the parts left out do not affect this call.)

Expected: "Try this" offers the pinned call and the proof as `exact …`. (The README says the `exact` term is offered
"when that term elaborates again"; nothing here suggests it should not.)

Happened: the proof is found, but only the pinned call is offered. There is no `[apply] exact …` line.

Messages:

```
Try this:
  [apply] solve_by_sat [mySuccAdd] (nodes := 4)
solve_by_sat: summary (N = 4 given, time limit 60 s):
  compiled in 0.00 s: 9 goal positions, 9 clauses
  N = 4: 11.7k variables, 121k clauses, 0.15 s, proof with 4 nodes
  N = 4 was given: the proof is not minimised
  total 0.15 s
```

With the hypothesis named, `| succ n ih => solve_by_sat [mySuccAdd] (nodes := 4)`, both suggestions appear, and the
`exact` term mentions `ih`.

Triage (Claude): **a bug.** The unnamed induction hypothesis is inaccessible (`✝`), and the proof uses it, so the printed
term does not parse. `exactSuggestion` (`SolveBySat/Tactic.lean`) retries as `(expose_names; exact …)`, but with the same
text, printed before the names were exposed, so that fails too. None of 10a's 54 re-elaboration goals has an
inaccessible hypothesis. Naming the hypothesis brings the suggestion back, which confirms the cause.

Decision (owner, 12 December 2026), for 10d-fix:

1. print the term with the inaccessible names exposed, and offer it as `(expose_names; exact …)`;
2. regression tests: this goal as written, and an inaccessible hypothesis from `intro` or `cases`, in
   `Test/M10TryThis.lean`'s re-elaboration check;
3. when the `exact` term is left out, the summary says so, and why.
4. the `exact` term is printed with its applied functions simplified (beta-reduced), falling back to the current form
   if the simplified text does not elaborate again; checked on the 54 re-elaboration goals and this one.

Fixed in 10d-fix (commits `09f796e`, `3b11268`); see NOTES.md.

## 2. Work keeps running after a call is cancelled

The file of finding 1, with `solve_by_sat!` calls tried and edited in `myAddZero`, `myAddSucc` and `myAddComm`:

```lean
theorem myAddComm (x y : ℕ) : myAdd x y = myAdd y x := by
  solve_by_sat! [myZeroAdd, mySuccAdd, myAddZero]
```

Expected: when a call is replaced (here by `sorry`), it stops, and nothing is left running.

Happened: with every `solve_by_sat` call replaced by `sorry` or finished, the computer kept working (the fans ran) for
a while, and the editor's colours and messages looked stale. Earlier, calls seemed to give a proof and then fail
(see the note at the end).

A controlled check (12 December, 13:14), printing each second the CPU used by the file's Lean worker in that second
and the number of `cadical` processes: the call above was pasted at about 13:14:20 and replaced by `sorry` at about
13:14:41. One `cadical` ran from 13:14:20 to 13:14:40; after the edit, the worker was idle within about 3 s and no
`cadical` was left. So the solver is killed as planned. That call's encodings were small.

Triage (Claude): **a bug.** `encodeTask` (`SolveBySat/Tactic.lean`) runs each encoding as a task. On cancellation or at
the deadline the call stops waiting for it, but the task is left to finish ("pure code cannot be stopped"). An
encoding with `induction` at N = 9 or 10 can take many seconds and gigabytes, so each edit that cancels such a call,
and each time limit reached while encoding, can leave one running; phase 2 of `solve_by_sat!` can start while phase 1's
encoding still runs. The worker held 2.1 GB afterwards.

The owner's requirement (12 December 2026): the user types `solve_by_sat [...]` or `solve_by_sat! [...]` and waits.
When the wait ends, either there is a proof, which the user pastes in place of the call, or there is not, and the user
moves on. An edit that affects the call stops everything it started, at once, and nothing is left running.

Decision (owner, 12 December 2026), for 10d-fix, before any more testing:

1. measure first how long an abandoned encoding runs today, on this call;
2. the encoding stops within about a second when its call is cancelled or reaches its deadline (checks for
   cancellation inside the encoder); the fallback, if that cannot be done cleanly, is an encoder in a separate process
   that can be killed;
3. the CNFs stay byte-identical (the off-switch scripts), and the encoder's speed is checked against 10a-2's measurement;
4. every stage of a call stops on cancellation within about a second, including the work after a proof is found (the
   pinned-call check and the `exact` re-elaboration);
5. tests: cancellation during a long encoding, and the time limit reached during one, each showing the encoding stops.

Note: the "proof, then fails" display is not explained yet. It may come from the same cause (a busy worker shows
messages late), or from stale messages. 10d-fix reproduces it with the language-server probe before deciding.

Fixed in 10d-fix (commits `c2ade2e`, `e0bff24`, `524e4cc`, `d1c6a78`, `39be76e`, `3b11268`); see NOTES.md.

## 3. A raw "not enough memory" error, and the summary lost

After 10d-fix (`cf41f59`). The file of findings 1 and 2, with `myAddSucc` and `myAddComm` proved, and:

```lean
theorem myAddAssoc (x y z : ℕ) : myAdd x (myAdd y z) = myAdd (myAdd x y) z := by
  induction z with
  | zero      => exact Eq.mpr (congrArg (fun y_1 => myAdd x (myAdd y zero) = y_1) (myAddZero (myAdd x y))) (congrArg (fun y => myAdd x y) (myAddZero y))
  | succ n ih => solve_by_sat [myAddSucc] (maxNodes := 12) (timeout := 180)
```

Expected: a proof, or a time limit or "no proof" message with the summary.

Happened: while solving N = 9 (the owner did not time it; perhaps 2 minutes):

```
solve_by_sat: N = 1: 869 variables, 4.2k clauses, solving…
solve_by_sat: N = 2: 5.7k variables, 43.8k clauses, solving…
solve_by_sat: N = 3: 17.2k variables, 160k clauses, solving…
solve_by_sat: N = 4: 33.9k variables, 341k clauses, solving…
solve_by_sat: N = 5: 57.1k variables, 602k clauses, solving…
solve_by_sat: N = 6: 91.4k variables, 996k clauses, solving…
solve_by_sat: N = 7: 136k variables, 1.5M clauses, solving…
solve_by_sat: N = 8: 186k variables, 2.1M clauses, solving…
solve_by_sat: N = 9: 246k variables, 2.8M clauses, solving…
resource exhausted (error code: 12, not enough memory)
```

The test computer has `vm.overcommit_memory = 0` (Linux's default). The owner ran the same call again later; it ended
within a few seconds (its messages were not recorded), and `free -g` showed about 5 GB in use and 24 GB available
throughout. The first run's length is uncertain, so the two runs may not differ as much as they seem.

A third run of the same call (14 December, about 08:54) ended the same way: the same lines for N = 1 to 9, then
`resource exhausted (error code: 12, not enough memory)`, after a minute or more. `free -g` near the end showed 5 GB in
use, 20 GB free and 24 GB available. So the error repeats, at the same N, with most of the memory free.

Two more calls gave the same error (15 December), in the owner's finished test file (`eval/m10/owner/Test1.lean`,
lines 104 to 112), on the `succ` cases of two `rw` chains:

- `myDistrib`: `solve_by_sat [myAddSucc, myMulSucc, myAddAssoc]`, where `rw [myAddSucc, myMulSucc, myMulSucc, ih,
  myAddAssoc]` works (5 rewrites);
- `myMulAssoc`: `solve_by_sat [myMulSucc, myDistrib]`, where `rw [myMulSucc, myMulSucc, myDistrib, ih]` works
  (4 rewrites).

Triage (Claude): **a bug,** in two parts.

1. **The message and the summary.** The error is the operating system's (errno 12, ENOMEM), passed through as an IO
   error. In `evalCall` (`SolveBySat/Tactic.lean`) such an error is neither the time limit nor a "no proof" answer, so
   it is rethrown as it is: the call ends with no word on what happened or what to do, and without the summary that
   should end every call.
2. **The cause, not yet confirmed.** Most likely, starting the SAT solver failed: a process of several gigabytes that
   starts a program can be refused with ENOMEM when `vm.overcommit_memory` is 0, which is why the project's machines
   set it to 1 (HANDOFF: lake's "not enough memory"). Every machine used so far has had 1, so no evaluation could see
   it. The memory in use on the later runs (about 5 GB of 30, with 24 GB available) makes a real shortage unlikely.

Decision (owner, 14 December 2026, as Claude recommended), for the next fix round:

1. reproduce it on the milestone 10 machine with `vm.overcommit_memory` set to 0 for the test, and find where the error
   comes from (starting the solver, or elsewhere), with the worker's memory at that moment;
2. every error while solving ends the call with the summary and a message that names the N and the stage, and says
   what to do; a test injects the error;
3. if it is the solver's start, find a way to start it that a large process can use under the default setting, and
   propose it before building it; a new Troubleshooting entry explains the message and the setting.

Fixed in 10d-fix-2 (commits `217e1e2`, `b2f12f0`, `2901d93`, `a8a50e4`): every error while solving now ends the call
with the N, the stage, what to do and the summary, and the README's Troubleshooting explains it; the cause (the solver
started by `fork`) was measured but not fixed, and its fix (starting the solver with `posix_spawn`) waits for the owner.
See NOTES.md.
The cause is fixed in 10d-fix-3 (commits `0dd23e4`, `fb518ba`): the solver is started with `posix_spawn`; see NOTES.md.

## 4. The README does not say what a long rewriting proof costs

The same goal as finding 3. `solve_by_sat [myAddSucc]` could not prove the `succ` case, although `rw [myAddSucc,
myAddSucc, myAddSucc, ih]` does; `(maxNodes := 12) (timeout := 180)` gave finding 3. Splitting the goal worked at once:

```lean
  | succ n ih =>
    have h1 : myAdd x (myAdd y (succ n)) = succ (myAdd x (myAdd y n)) := by
      solve_by_sat [myAddSucc]
    solve_by_sat [myAddSucc]
```

Expected: the README to say when a goal is too large for one call, and what to do.

Triage (Claude): **a confusing document.** Each lemma or hypothesis used is a node, and a rewrite at depth d costs
about d + 1 nodes, so four rewrites, one of them inside `myAdd x (…)`, come to about 10 to 12 nodes: at or past
`maxNodes` 10, and past the time limit where the SAT problems are millions of clauses (2.8M at N = 9). The README says
neither, and its Tips do not mention splitting a goal with `have`. Nothing is wrong with the tactic here.

Decision (owner, 14 December 2026, as Claude recommended), for the next fix round: a tip in the README, near the top of Tips, saying roughly how many
nodes a proof costs (a node per lemma or hypothesis used, about d + 1 per rewrite at depth d), that a call past about
7 or 8 nodes with rewriting is often slow, and to split long chains of rewrites with `have`, with this example
(compiled in `Test/Readme.lean`). The "no proof" and time-limit entries of Troubleshooting point to it.

A second example (14 December). `myMulSucc (x y : ℕ) : myMul x (succ y) = myAdd (myMul x y) x`, whose `succ` case
`rw` proves with 8 rewrites (`mySuccMul` twice, `myAddSucc` twice, `← myAddAssoc`, `myAddComm y n`, `myAddAssoc`,
`ih`). One call, `solve_by_sat [mySuccMul, myAddSucc] (nodes := 12) (timeout := 180)` on part of it, reached the time
limit. Split into five calls, every one succeeds:

```lean
  | succ n ih =>
    have hL : myMul (succ n) (succ y) = succ (myAdd (myMul n (succ y)) y) := by
      solve_by_sat [mySuccMul, myAddSucc]
    have hR : myAdd (myMul (succ n) y) (succ n) = succ (myAdd (myAdd (myMul n y) y) n) := by
      solve_by_sat [mySuccMul, myAddSucc]
    have hC : myAdd (myAdd (myMul n y) y) n = myAdd (myAdd (myMul n y) n) y := by
      solve_by_sat [myAddAssoc, myAddComm]
    have hM : myAdd (myMul n (succ y)) y = myAdd (myAdd (myMul n y) y) n := by
      solve_by_sat
    solve_by_sat
```

`hL`, `hR` and `hM` came back almost at once. `hC` was proved at N = 6, certified minimal, in 20.76 s (2.7M clauses at
N = 6), by `Eq.trans (Eq.trans (myAddComm (myAdd (myMul n y) y) n) (myAddAssoc n (myMul n y) y)) (congrArg (fun y_1 =>
myAdd y_1 y) (myAddComm n (myMul n y)))`: one node fewer than Claude's estimate. The last call was proved at N = 6,
minimal, in 8.36 s, from the hypotheses alone. Its pinned call is `solve_by_sat [] (nodes := 6)`. This is a good
example for the tip: each step names only the lemmas it needs, and the steps without lemmas use the hypotheses above.

Fixed in 10d-fix-2 (commit `2901d93`); see NOTES.md.

## 5. The pinned call writes an empty list

The last call of finding 4's second example, a bare `solve_by_sat`, was proved, and "Try this" offered:

```
  [apply] solve_by_sat [] (nodes := 6)
```

Expected: `solve_by_sat (nodes := 6)`. Since 10d-fix the list is optional, so `[]` is noise.

Triage (Claude): **a wish.** The pinned call prints the list even when it is empty, as 10d-fix's prompt asked. The
README also writes `solve_by_sat []` in its examples (lines 107 to 264 at `52f87b0`), from before the list was optional.

Decision (owner, 14 December 2026), for the next fix round, in 1.0.0: leave the brackets out wherever possible.

1. The pinned call omits the list when it is empty, in both tactics (`solve_by_sat (nodes := 6)`,
   `solve_by_sat! (nodes := 6) (induction := true)`); it always pins `(nodes := k)`, so it is never bare.
2. The README's examples and the docstrings write the call without `[]` when the list is empty, and say once that the
   list may be left out. Change `README.md` and `Test/Readme.lean` together; guarded texts that change, change by
   decision.
3. Tests: the pinned call of an empty list re-elaborates and closes its goal, in both tactics, bare and with options.

Fixed in 10d-fix-2 (commits `217e1e2`, `6daea22`, `2901d93`); see NOTES.md.

## The end of the first round (15 December 2026)

The owner finished his first test file, `eval/m10/owner/Test1.lean` (committed verbatim; md5
`eeba08ca5cd074cd341d08e0d85c2415`): addition and multiplication on a hand-made `myNat`, with each proof found by
`solve_by_sat` pasted in from "Try this", and some calls left as comments. Single calls proved the `succ` case of
`myAddZero` (finding 1), both cases of `myMulComm`, the `succ` case of `myMulOne`, and the `zero` cases of `myMulSucc`, `myDistrib` and
`myMulAssoc`; `have` chains proved `myAddAssoc` and `myMulSucc` (finding 4). The `rw` chains of 4 and 5 rewrites in one
call gave finding 3.

The owner wants to see, after the next fixes, whether one call can find proofs of four or five rewrites, and to test
further. The next fix round also builds three features the owner added to 1.0.0 on 15 December (an attribute
`@[solve_by_sat]`, grouped options, and exporting the SAT problem with a check of a solution): M10_PLAN amendment 7.6.
