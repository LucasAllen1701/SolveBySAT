# Solve By SAT: milestone 10 plan (the last)

Lucas Allen · 9 December 2026

**Status: milestone 10 is complete (amendments 7.1 to 7.10), and with it the project. Its data is archived on tag `m10-data`, the code and reports are merged into `main`, and `main` is tagged `v1.0.0` (7.10).** Milestone 10 is the last milestone of the project (M9_PLAN 6.11, 6.14, 6.15). It makes `solve_by_sat` usable by others, measures it as they will run it, lets the owner test it, and ships version 1.0.0. The scope was set by the owner on 4, 7 and 9 December 2026. Work set aside is in `LATER.md` in the claude.ai project. The specification is `SPEC.md`, revised for milestone 9.

## 1. Aims, stages and rules

| Stage | Work |
| --- | --- |
| 10a | The features: N search, a time limit, feedback while it runs, cancellation, the heartbeat message, `solve_by_sat!`, `(classical := true)` and "Try this" (section 2) |
| 10b | The user guide (section 3) |
| 10c | The final evaluation and the limits study, pre-registered (section 4) |
| 10d | The owner's own testing, and fixes (section 5) |
| 10e | The release: SPEC revision, merge, tag `v1.0.0` (section 6) |

**The machine** (from 10a). Milestone 10 runs on a third computer, used only for computation:

- an Intel Core i5-10400 (6 cores, 12 threads, 2.9 to 4.3 GHz);
- 31 GiB of memory, with **no swap**;
- a 233 GB disk.

The rules for it:

- **The memory cap is 24 GB per run,** with `MemorySwapMax=0`. That leaves about 7 GiB for the system and the programs beside it. With no swap, the margin matters.
- **One run at a time** in evaluations, so that solve times are comparable.
- **No large scratch files.** No DIMACS dumps and no CNFs kept on disk; counts are recorded instead.
- **Results are compared only within one machine.** Every comparison in 10c runs its own baseline here.

**Rules carried over:**

- the standing rules of the handoff note;
- pre-registration of every evaluation;
- an argument written before code where an encoding changes (none is planned);
- every test sets its options explicitly (`pin_option`, M9_PLAN 6.15);
- `run_all`'s exit status in every end record.

**The CNF does not change.** 10a's features act around the encoder. For a given N and set of options, every CNF is byte-identical to milestone 9's, which the off-switch scripts check.

**Branch.** The work runs on a branch `m10` made from `main` (`52b457d`). At the end, it is merged into `main` and tagged (section 6).

## 2. 10a: the features

### 2.1 N search

- **When `(nodes := N)` is left out,** the tactic searches for the smallest proof:
  1. it compiles once;
  2. it starts at R1's lower bound s(root), or at 1;
  3. it encodes and solves at each N in turn, up to a maximum, which is 10 by default (option `maxNodes`);
  4. the first satisfiable N gives the proof, which is minimal if every smaller N was answered UNSAT.

  An early exit with s(root) = ∞ ends the search at once.
- **When `(nodes := N)` is given,** the meaning is unchanged: one CNF for "at most N nodes", not minimised.
- **Messages.**
  - **Every N answered UNSAT:** "no proof with at most 10 nodes exists in the class".
  - **The time limit cut the search short** (2.2): "no proof with at most k nodes; stopped at N = k + 1 after T s".
  - **A proof found after a smaller N hit a limit** is not certified minimal, and the message says so.
- **Pinning first.** Today, leaving out `(nodes := N)` means N = 8. Every test that leaves it out is pinned to `(nodes := 8)` before the change, as the defaults stage pinned options (M9_PLAN 6.15). `run_all` must then give the same results as milestone 9's end record.

### 2.2 A time limit

- **The option** `timeout` (in seconds, for the whole call; 0 means none) bounds the search. Its default is provisional at 60 s, and is set by amendment after 10c's limits study.
- **The solver** gets the time left as its own limit. When the limit is reached, the tactic stops with the message of 2.1, and says how to allow more time.
- **Where Lean's own limits stop the call first,** they still apply: `maxHeartbeats` (2.5), and the user cancelling (2.4).

### 2.3 Feedback while it runs

- **Claude Code first finds what Lean 4.36 can show while a tactic is still running,** and records it in NOTES.md. Lean's editor usually shows a tactic's messages only when it finishes. Places to look include incremental elaboration's snapshot reporting, messages logged from a task, and the language server's progress reporting.
- **It implements the best available,** in this order:
  1. **live lines in the editor,** one per N, for example "N = 4: 1.2M clauses, solving…";
  2. otherwise, **the same lines on the standard error stream,** which `lake build` and `lake env lean` show as they come;
  3. **always, a summary when the call ends:** each N tried, with its CNF size, its time and its answer. On success it goes in the "Try this" message (2.8); on failure, in the error.
- **If live editor lines are impossible in 4.36,** that is recorded with the evidence. It is not a stop.

### 2.4 Cancellation

- **When Lean cancels the elaboration,** for example because the user edits the file, the tactic stops within about a second, and **kills the solver process**. Today the solver runs as a separate program and is not stopped.
- **The tactic checks for cancellation while it waits for the solver,** and between N, through Lean's cancellation token or `checkSystem`.
- **A test** cancels a long call (a CNF that takes the solver well over a second) through the cancellation token. It checks that the call ends, and that no solver process is left behind.

### 2.5 The heartbeat message

When a call runs out of heartbeats, the error says:

- that `solve_by_sat` ran out of heartbeats;
- at which N, and while doing what: compiling, encoding or decoding;
- the CNF size so far;
- how to raise the limit (`set_option maxHeartbeats …`), and that a smaller H, a smaller N, or fewer options reduce the cost.

### 2.6 `solve_by_sat!`

- **It takes the same arguments as `solve_by_sat`,** and runs in two phases:
  1. the call as given, with the defaults and N search;
  2. if that finds no proof, the same call with `rewriteMiddle`, `induction` and its proof fields turned on.

  Options given in the call apply to both phases.
- **Classical moves are not included** (M9_PLAN 6.14). `(classical := true)` adds them to both phases.
- **Each phase has the full time limit,** and the messages name the phase that found the proof, or the reason each phase failed.

### 2.7 `(classical := true)`

A shorthand that turns on `byCases` and `byContra`, in both tactics, also as `set_option solve_by_sat.classical`. The documentation and the summary say that the proof may then use `Classical.choice`.

### 2.8 "Try this"

On success, the tactic offers suggestions through core's `TryThis`:

1. **a pinned call:** `solve_by_sat` with only the constants of H the proof uses, `(nodes := k)` at the N found, and the options it needed that differ from the defaults;
2. **the proof term,** as `exact …`.

`solve_by_sat.suggest` (default true) turns this off.

**Every suggestion must work when pasted.** A test re-elaborates each suggestion and checks that it closes its goal. It runs on at least 30 goals: the Lean tests of milestones 2 to 9, and goals from each benchmark. If a printed term does not re-elaborate, the pretty-printer's settings are adjusted (for example explicit arguments where needed). If it still fails, that suggestion is left out and only the pinned call is offered, and the rate is reported.

### 2.9 Tests and acceptance

- **The pins:** the full `run_all` after pinning gives milestone 9's results.
- **For each feature, a Lean test file** with its successes and failures. Each uses an explicit time limit, so that the tests do not depend on the machine.
- **The off-switch scripts:** byte-identical CNFs.
- **The full `run_all`,** with its exit status.

10a is accepted when all of these pass.

## 3. 10b: the user guide

- **`README.md` in the repository is the user guide,** written by Claude Code from the code and SPEC.md, reviewed by Claude in the claude.ai project, then by the owner. It covers:
  1. what `solve_by_sat` is, in one paragraph, and what it is not;
  2. **installation:** Lean 4.36.0, the `require` line for a Lake project, and the SAT solver (the CaDiCaL that ships with Lean);
  3. **a quick start,** with three examples;
  4. **the options,** with defaults and what each costs (SPEC 7.6; M9_PLAN 6.15's measurement);
  5. **N search, the time limit, the feedback, and "Try this";**
  6. **`solve_by_sat!` and `(classical := true)`:** constructive against classical proofs, and `#print axioms`;
  7. **what it can prove,** with an example per kind (SPEC 2.3), and **what it cannot** (SPEC 2.4), in plain terms;
  8. **tips:**
     - keep H small;
     - when to turn on `induction`;
     - splitting on any proposition with `have h := Classical.em p`, then `cases`;
     - core Lean has no `by_contra`, so use `apply Classical.byContradiction`;
  9. **troubleshooting:** the messages and what to do about each.
- **Every Lean example in the guide is compiled by a test** (`Test/Readme.lean`), so the guide cannot drift from the code.
- **The docstrings** of both tactics agree with the guide.

## 4. 10c: the final evaluation and the limits study (pre-registered)

### 4.1 The final evaluation

- **The population.** Milestone 7's main run: 3,000 Tier A and 3,000 Tier B goals (`eval/final/results.jsonl` on tag `m7-data`, md5 `944cc58e53ee2b4ce17ee1e83d29bab1`), whatever their status in milestone 7, so that coverage is estimated for the same population.
- **The sample.** 300 goals per tier, ranked by the SHA-256 of `"10001:<key>"`, ascending, ties broken by the key. The sample file `eval/m10/sample.tsv` has one line per goal, `<tier>\t<key>`, Tier A first. Its md5 is recorded before any run.
- **The specs.** Each goal uses milestone 7's spec: the oracle H and the tier.
- **The settings,** each with N from 1 to 10:
  - **off:** every milestone 9 option off, as milestone 8's tactic;
  - **defaults:** `iffEq`, `rewrite` and `cases`;
  - **bang:** as `solve_by_sat!`. The defaults first, and for goals not proved, the second phase of 2.6.
- **The limits:** solver 20 s per call, N loop 120 s, watchdog 300 s, P = 1, the 24 GB cap. These are milestone 7's time limits, so the "off" setting is comparable in kind with milestone 7's records.
- **A consistency check,** before the runs: 9a-5's `strict_B` (40 runs) on this machine, at its settings and a 10 GB cap. Where both machines answered an N, the answers must agree. The speed ratio is recorded.
- **Stop rules:**
  - a decoder failure, or an internal error;
  - at an N that both answered, "off" SAT and "defaults" UNSAT, or "defaults" SAT and the second phase UNSAT. Adding clauses cannot remove a proof.
- **The report** gives:
  - coverage per tier and setting, with Wilson 95% intervals, beside milestone 7's 4.7% and 27.9%;
  - the transitions between settings;
  - proved at N;
  - certified "no proof ≤ 10" answers;
  - time and peak memory;
  - the rules used, by kind.

### 4.2 The limits study

- **Group L1:** every benchmark goal not proved in its stage's setting with every useful option. That setting is:
  - `MathBench`: `B_all`;
  - `MathBench2`: `B2_rwci`;
  - `MathBench3`: `B3` with every option;
  - `MathBench4`: `B4` with `induction`.

  Claude Code lists them from the stages' results files, with their settings, before any run.
- **Group L2:** 50 goals of 9a-5's `strict_R` that ended at a solver timeout or a memory crash, ranked by the SHA-256 of `"10002:<key>"`, in their 9a-5 setting.
- **The limits:** solver 300 s per call, N loop 1,800 s, watchdog 3,600 s, the 24 GB cap, **N from 1 to 12.**
- **Recorded:** the outcome, the N, the time to the proof, and the peak memory.
- **The report** says how many limits were only impatience, and what time limit would have proved what share. That sets 2.2's default, by amendment.

### 4.3 Pilot and projection

Run 5 runs of each part, then project the whole stage. If the projection exceeds 96 hours, propose a reduction and wait. Otherwise run detached, and push a status file as you go.

### 4.4 The report

`eval/m10/FINAL.md`, from the data files alone, with a data guard, regenerating byte-identically. It states facts.

## 5. 10d: the owner's testing

- **The owner uses `solve_by_sat`** on goals of their own choosing, from the user guide alone. Each finding goes in `TESTING.md` in the repository, with:
  - the goal and the call;
  - what was expected, and what happened;
  - the messages.
- **Claude triages the findings** in the claude.ai project. Each is one of:
  - a bug;
  - a confusing message or document;
  - a limitation of the class, already stated or not;
  - a wish.
- **Fixes go into a stage 10d-fix,** with a regression test for each and the full `run_all`. A wish is recorded in `LATER.md` unless the owner wants it in 1.0.0.
- **This repeats** until the owner is satisfied.

## 6. 10e: the release

- **SPEC.md** is revised for milestone 10 by Claude, in the claude.ai project.
- **The merge:** `m10` is merged into `main` as for milestones 8 and 9, with its bulk data on a tag `m10-data`.
- **The release:**
  - `main` is tagged `v1.0.0`, with release notes;
  - a check that a fresh Lake project with `require solvebysat from git "…" @ "v1.0.0"` builds, and proves the guide's quick-start examples.

## 7. Amendments

### 7.1 After 10a: the tactic is precompiled (9 December 2026)

**10a record.** NOTES.md ("10a: the features") has the details. The stage was checked independently:

- M10_PLAN.md on `m10` has the md5 given;
- `SolveBySat/` changes only in `Tactic.lean` and `Solver.lean`;
- the off-switches are byte-identical;
- `run_all` exited with status 0 (211 min, tree `8021159`).

What it found:

- **The pins.** 12 calls in `Test/M9Lean.lean` relied on N = 8. Once they were pinned, `run_all` gave milestone 9's results, with 0 normalised differences.
- **Live feedback works in the editor.** An incremental tactic can resolve its snapshot one line at a time, and the language server shows each line as it comes. On the command line, and under combinators that are not incremental, the lines go to the standard error stream. The summary is always given.
- **Cancellation.**
  - `CancelToken.onSet` kills the solver (SIGTERM, then SIGKILL after 1 s, with the child reaped), and the call polls the token every 1 to 50 ms.
  - The encoding runs as a task that the call stops waiting for, at the deadline or on cancellation. Its heartbeats are added to the call's.
- **"Try this."** On 54 goals, the pinned calls and the exact terms re-elaborate 54 of 54, all with the default pretty-printer settings.
- **Deviations, accepted:**
  - the existing checkout was used in place of a fresh clone;
  - the eight features share one driver, so they were committed as one commit;
  - a new option, `feedback` (default true), which the tests written before milestone 10 pin off;
  - the message "not certified minimal" cannot occur under the plan's time limit, so it is kept but untested.
- **Two bugs, found by the old tests and fixed:**
  - messages logged before an error were lost, because the error was caught in `TacticM`;
  - a heartbeat check after encoding changed two answers with an explicit `(nodes := N)`. It is now made only in the N search.
- **The finding: the tactic runs interpreted.** In a user's file, the `SolveBySat` library is not precompiled, so the encoder runs in Lean's interpreter, about 60 times slower than compiled (12.9 s against 0.2 s for one encoding). The evaluation harness is compiled, so the evaluations of milestones 7 to 9 did not see this. Under the default `maxHeartbeats`, the N search then reaches only about N = 7, and some milestone 9 proofs at N = 6 do not finish within 60 s.

**Decision** (the owner, 9 December 2026): **the library is precompiled** (`precompileModules`). The alternatives were:

- an encoder outside Lean's process, which has more parts for users to build and keep in step;
- documenting the slowness.

The out-of-process encoder is kept as the fallback if precompiling does not work for a package used as a dependency.

**10a-2, precompiling.**

1. **Build.** Turn on `precompileModules` for the `SolveBySat` library, in the lakefile's own syntax for the installed Lake. Build everything.
2. **No CNF changes.** The off-switch scripts give byte-identical CNFs.
3. **Where the tactic runs compiled.** Check each way a user runs it, and record how each was confirmed (timing, or the shared library being loaded):
   - the editor (`lake serve`, through 10a's LSP probe);
   - `lake build` of a file that imports the package;
   - `lake env lean` on a file.
4. **The measurement,** interpreted against compiled, on a fixed set of 10 goals from the benchmarks and the Lean tests: the encoding time and the heartbeats at each N from 1 to 10. Also record:
   - how far the N search reaches under Lean's default `maxHeartbeats` and the 60 s limit;
   - how many of 10a's 54 re-elaboration goals finish under those defaults.
5. **Heartbeats.** If the N search still cannot reach N = 10 on these goals under the default `maxHeartbeats`, report it with the numbers, and propose how the tactic should treat the encoder's heartbeats. Two possibilities: keep counting them, or bound the encoding by the time limit only. This is not a stop; the owner decides.
6. **A downstream project.** Make a fresh Lake project outside the repository, with `require` on the package, as a local path and as the git branch `m10`. Build it, and run the quick-start goals of the README's plan (three goals from 2.3 of SPEC) in a file. Confirm:
   - the proofs;
   - that the tactic runs compiled there;
   - the build time and the disk space the dependency takes.

   **If the precompiled library cannot be loaded downstream, stop and report.** The fallback is then the owner's decision.
7. **Tests.**
   - The full `run_all`, with its exit status.
   - Tests whose outcome depends on heartbeat counts are recorded where their counts change. A test that checks a heartbeat message keeps exercising it, for example with a lower `maxHeartbeats` in that test. Its expectation is changed only with the reason, never weakened.

### 7.2 After 10a-2: the heartbeats, and the tests run compiled (10 December 2026)

**10a-2 record.** NOTES.md ("10a-2: precompiling") and `eval/m10/precompile/` have the details. The stage was checked independently:

- M10_PLAN.md on `m10` has the md5 given;
- outside the tests, only `lakefile.toml` changed (`precompileModules = true`);
- the off-switches are byte-identical, and so are the tactic's DIMACS texts on 96 CNFs, interpreted against compiled;
- `run_all` exited with status 0, with no difference from 10a's record.

What it found:

- **Compiled, the encoding is about 49 times faster** (43 to 123 times), **and uses about 37 times fewer heartbeats.**
- **Where it runs compiled:** in the editor (`lake serve`, or `lean --server` under Lake), in `lake build`, and in `lake lean`. It does not run compiled under a bare `lake env lean`, unless that is given `--plugin`. `run_all` ran its Lean tests that way, so they still ran interpreted.
- **The reach under the defaults** (200,000 heartbeats, 60 s), on 10 goals. Compiled, 9 reach N = 10. A trichotomy goal with `byCases` stops at N = 7 on heartbeats, although its proof is at 7 and takes 27 s. 10a's 54 re-elaboration goals are all proved under the defaults, in 7 s compiled and 39 s interpreted.
- **A downstream project** that requires the package, as a path and as git, builds and proves the quick-start goals compiled, with no axioms. The build takes 70 s from scratch, and the dependency takes 77 MB.
- **A test change, accepted.** `Test/M10Cancel.lean`'s encoding case now runs at N = 6, with the token after 0.1 s. Compiled, N = 5's encoding ended before the token. The expectation is unchanged.

**Decisions** (the owner, 10 December 2026; both proposed by Claude Code, and recommended by Claude):

1. **With a time limit, the encoding's heartbeats are not counted.** When `timeout > 0`, the encoding task's heartbeats are not added to the call's. The encoder is pure and terminates, and the time limit and cancellation already bound it.
   - Compiling, decoding and the elaborator's own work still count.
   - With `timeout = 0`, nothing else bounds the encoding, so its heartbeats count, as now.
   - The cost: the search under a time limit depends on the machine. It already did, through the solver's time.
2. **`run_all` runs its Lean tests compiled,** as users run the tactic. It passes the shared library as a plugin, on its `lake env lean` lines and in the Lean suites' scripts.
   - `Test/M10Heartbeats.lean`'s limits are set in compiled counts, and every heartbeat message stays tested.
   - The suites' heartbeat settings are rechecked.
   - Every result that changes against 10a-2's record is listed, with its reason. A change whose reason is not heartbeats or time stops the stage.

**For 10b, the user guide also says:**

- run the tactic in the editor, with `lake build` or with `lake lean`. A bare `lake env lean` runs it interpreted, about 50 times slower;
- the dependency's build takes about a minute and 77 MB;
- the time limit and the heartbeat limit, and which one bounds what.

### 7.3 After 10b: corrections to the guide, and 10c pre-registered (10 December 2026)

**10b record.** NOTES.md ("10b: the user guide") has the details. The stage was checked independently:

- M10_PLAN.md on `m10` has the md5 given;
- `SolveBySat/Tactic.lean` changed only in `encodeTask` and the docstrings;
- `run_all` exited with status 0, with its Lean tests compiled. It took 87 min, against 211 interpreted, with no normalised difference from 10a-2's record. Its tree was marked dirty only by NOTES.md and CLAUDE.md, which `run_all` does not read.

What it found:

- **The heartbeats** (7.2, decision 1). The trichotomy goal is proved at its least N, 7, under every default, in about 27 s. With `(timeout := 0)` the encoding still counts. The heartbeat message is tested at every stage.
- **The tests run compiled** (7.2, decision 2). The suites' heartbeat settings still cover their calls, and no result changed.
- **The guide.** `README.md` has 14 Lean blocks, all in `Test/Readme.lean`, verbatim and in order, with `Test/readme_check.py` in `run_all`. 5 of them are guarded by the messages the guide shows.
- **Deviations, accepted:**
  - 10a's heartbeat case with a time limit now expects the new behaviour, and its twin without one keeps the old expectation;
  - `Test/Readme.lean` relies on the default of `inductionProofFields`, which `pin_option` cannot express;
  - the two `theorem` blocks are compiled but not guarded;
  - the installation says `rev = "main"`, which is right after the merge (10e).

**Corrections to the guide** (Claude's review, accepted by the owner). Each changes prose only, so `Test/Readme.lean` is unaffected.

1. **`byCases`'s candidates are the propositions of the problem,** not only of the goal (SPEC 4.7.5).
2. **"13% need more than 2.5 GB"** was measured in milestone 8, without rewriting. The guide says so.
3. **The sentence about a proof "not certified minimal" is removed.** Every time limit ends the call, so the search never goes on past an N that hit one, and the case cannot occur. The summary line that reports it is unreachable. It is harmless, and is left until 10e.
4. **Cancellation** follows an edit at or above the running call, not only above it.

**10c, the final evaluation, pre-registered** (section 4, made exact).

- **The sample** of 4.1 is computed from `eval/final/results.jsonl` on tag `m7-data` (md5 `944cc58e53ee2b4ce17ee1e83d29bab1`).
  - **The population:** the keys starting `main:A/` (3,000) and `main:B/` (3,000).
  - **The ranking:** by the SHA-256 of `"10001:<key>"`, ascending, ties broken by the key; the first 300 of each tier.
  - **The file** `eval/m10/sample.tsv`: lines `<tier>\t<key>`, Tier A first, ending with a newline. **Its md5 must be `d8d14e366d9b928b77f9dc0e4306f338`.** The first keys are `main:A/System.Platform.eight_le_numBits` and `main:B/ByteArray.extract_add_four/59`.
  - Milestone 7 proved 13 of its Tier A goals and 86 of its Tier B goals.
- **Group L1 of 4.2** has these 15 goals, in the settings 4.2 names. Claude Code checks the list against the stages' results files before any run.
  - **`MathBench`,** in 9b's `B_all` (with 9b-m's memory reruns): `div_add`, `div_mul_of_or`, `list_forall_mem_cons`, `list_mem_append_comm`, `list_mem_map_of_forall`, `list_mem_singleton`, `order_ge_or_lt_of_le`, `parity_even_add`, `set_union_inter_distrib`;
  - **`MathBench2`,** in 9c's `B2_rwci`: `list_nil_or_cons`, `list_append_nil`, `list_mem_append_right`;
  - **`MathBench3`** in 9c-2's `B3_rwci`: none;
  - **`MathBench4`,** in 9b-2's `B4_rwcbcci`: `split_eq_trichotomy`, `mixed_split_rewrite`, `mixed_split_exists`.
- **Group L2 of 4.2.** The population is 9a-5's `strict_R` runs whose outcome was a timeout or a crash: 177 goals (176 timeouts, 1 crash). Rank them by the SHA-256 of `"10002:<key>"`, ascending, ties broken by the key, and take the first 50. The file `eval/m10/sample_L2.txt` has one key per line, ending with a newline. **Its md5 must be `d1f935ec5e7b11132109f7626dfc5396`.** The first key is `main:B/UInt16.lt_iff_le_and_ne/0`.
- **The "bang" setting** runs the defaults first, then, for a goal they did not prove, the second phase (2.6) with its own N loop and limits. Both phases are recorded.
- **The default `timeout`** is set by an amendment after 10c, from the limits study.
- **Disk.** Before the runs, at least 15 GB must be free. No CNF is kept.

### 7.4 After 10c: the results, and the time limit (11 December 2026)

**10c record.** NOTES.md ("10c: the final evaluation") and `eval/m10/FINAL.md` have the details. The stage was checked independently:

- M10_PLAN.md on `m10` has the md5 given, and both samples are byte-identical to 7.3's;
- the tactic, the encoder and the defaults are unchanged; `README.md` has 7.3's four corrections;
- FINAL.md regenerates byte-identically from the data;
- coverage, the Wilson intervals, the transitions, the stop rules (0 SAT-to-UNSAT at 2,764 N for off against the defaults and 2,415 for the defaults against the second phase) and the limits study recompute from the records;
- `run_all` exited with status 0, compiled (90 min, tree `53db00a`, marked dirty only by NOTES.md and `report.py`).

What it found (300 goals per tier, N ≤ 10, milestone 7's limits, the 24 GB cap):

| setting | Tier A | Tier B |
| --- | --- | --- |
| milestone 7, the same goals | 13 (4.3%) | 86 (28.7%) |
| off | 13 (4.3%, 2.5–7.3%) | 87 (29.0%, 24.2–34.4%) |
| defaults | 28 (9.3%, 6.5–13.2%) | 124 (41.3%, 35.9–47.0%) |
| bang | 29 (9.7%) | 125 (41.7%) |

- **The consistency check:** 40 of 40 agree with 9a-5's records where both answered; this machine is 2.83 times faster.
- **Off against milestone 7:** all 99 of milestone 7's proofs again, at the same N, and 1 more (a memory crash there).
- **Off against the defaults:** 52 gained, 0 lost, every common proof at the same N. 154 of off's 405 certified "no proof ≤ 10" answers become timeouts.
- **The second phase** proves 2 of the 448 goals the defaults did not prove. It turns 93 "no proof" answers into timeouts, and 6 runs reach the 24 GB cap, between 123 and 179 s into the call.
- **Time:** 98% of the defaults' proofs within 30 s and all within 60 s (under milestone 7's 20 s per solver call).
- **The limits study** (300 s per solver call, 1,800 s per N loop, N ≤ 12): 15 of 65 goals proved (L1 9 of 15, L2 6 of 50), one at N = 11. Of the 61 goals that ended at a limit in their stage, 34 were only impatience. The study's proofs took up to 487.6 s: 2 within 30 s, 6 within 60 s, 8 within 120 s and 12 within 300 s.
- **Deviations, accepted:**
  - the baselines of milestone 7 were not run, so that each goal's time went to the N loop;
  - memory is measured per goal as the larger of the process's size at the goal's end and the solver's peak, because a shard of 50 goals shares one process.

**Decision** (the owner, 11 December 2026, as Claude recommended): **the default `timeout` stays at 60 s,** and is final; 2.2's "provisional" is superseded. The reasons:

- every proof of the final evaluation came within 60 s;
- 120 s would add about 2 proofs in the study's 65 hard goals;
- every call that fails at the limit waits the whole limit, and about a third of the defaults' calls do;
- the tactic has no memory cap of its own, and the memory crashes came after 2 minutes.

**The guide** says, under the time limit message, that a longer limit lets memory grow.

**10d begins.** `TESTING.md` is added: how the owner sets up a project for testing (on branch `m10` until the merge), and the form of a finding (section 5).

### 7.5 During 10d: the first findings, and 10d-fix (12 December 2026)

**10d so far.** The owner tests from `README.md` alone, on another computer (an AMD Ryzen 7 7800X3D, 8 cores and 16 threads, 30 GiB of memory, 2 GiB of swap), in a project that requires `rev = "m10"`. The findings are in `TESTING.md` on `m10`, with Claude's triage and the owner's decisions. The owner stopped after finding 2, so that it is fixed before testing goes on.

**Found before the testing** (10c end):

1. a bare `solve_by_sat`, with no `[…]`, is a parse error, although the docstring says every argument is optional;
2. the description of the option `solve_by_sat.timeout` still calls 60 s provisional (7.4 made it final);
3. the README gives the dependency as 77 MB; it is 89 MB.

**Finding 1: no `exact` suggestion when the proof uses an inaccessible hypothesis.** In `induction x with | succ n => solve_by_sat [mySuccAdd] (nodes := 4)`, the induction hypothesis has no name, so it is inaccessible (`✝`). The proof uses it, so the printed term does not parse. `exactSuggestion` retries as `(expose_names; exact …)`, but with the same text, printed before the names were exposed. Naming the hypothesis (`| succ n ih`) brings the suggestion back. None of 10a's 54 re-elaboration goals has an inaccessible hypothesis. The suggestion that did appear also showed each rule's proof as a function applied to its arguments, such as `(fun x y z h₁ h₂ => Eq.trans h₁ h₂) …`, which is hard to read.

**Finding 2: work keeps running after a call is cancelled.** With every call replaced by `sorry`, the owner's computer stayed busy for a while, and the editor's colours and messages looked stale. A check with the owner showed that the solver is killed on cancellation, as planned. But `encodeTask` only stops waiting for the encoding: the encoding itself runs on to the end, on cancellation and at the deadline alike. With `induction`, at N = 9 or 10, that can be many seconds and gigabytes. Phase 2 of `solve_by_sat!` can start while phase 1's encoding is still running. Earlier, some calls also seemed to give a proof and then fail; that is not explained yet.

**Found by Claude while preparing 10d-fix.** The solver is started without a time limit of its own (2.2 said it gets the time left). The call kills it at the deadline. But if Lean's server dies while a solver runs, nothing stops the solver.

**The owner's requirement** (12 December 2026). The user types `solve_by_sat [...]` or `solve_by_sat! [...]` and waits. When the wait ends, either there is a proof, which the user pastes in place of the call, or there is not, and the user moves on. An edit that affects the call stops everything the call started, at once, and nothing is left running.

**What the tactic cannot control** (Claude's assessment, accepted by the owner). These are documented, not fixed:

- **Lean decides which edits restart a call.** Lean elaborates again everything after an edit, so an edit above a call restarts it, even one that does not concern it. Replacing a call by its `exact` term avoids this.
- **Calls in different declarations run at the same time.** They share the processor, and the time limit is real time, so a call can fail at the limit beside others where it would succeed alone. A limit on simultaneous calls is recorded in `LATER.md`, not built.
- **If Lean's server dies abruptly,** a running solver outlives it, until its own time limit. With `(timeout := 0)` it has none.
- **Memory is not always returned to the system at once** after a large encoding stops.

**Decisions** (the owner, 12 December 2026, as Claude recommended):

1. **The items found before the testing are fixed.** The list `[…]` becomes optional (an empty list when it is left out), in both tactics; the `timeout` description says 60 s is the default; the README says 89 MB.
2. **Finding 1.**
   1. The `exact` term is printed with the inaccessible names exposed, and offered as `(expose_names; exact …)`.
   2. It is printed with its applied functions simplified (beta-reduced). If that text does not elaborate again, the current form is offered instead.
   3. When the `exact` term is left out, the summary says so, and why.
   4. Regression tests: the owner's goal as written, and inaccessible hypotheses from `intro` and from `cases`. The 54 re-elaboration goals are checked again, with the count of terms that needed decision 2.2's fallback.
3. **Finding 2: nothing a call starts outlives it.**
   1. **First, the measurement:** how long an abandoned encoding runs today, on the owner's call, and in the editor through the language-server probe of 10a.
   2. **The encoding stops** within about a second when its call is cancelled or reaches its deadline. The encoder checks for cancellation as it works. If that cannot be done cleanly, the work stops for the owner's decision. The fallback is an encoder in a separate process that can be killed.
   3. **Every other stage stops too,** within about a second: compiling, decoding, and the work after a proof is found (the pinned-call check and the `exact` re-elaboration). Every place that encodes is covered.
   4. **The solver gets its own time limit:** with a time limit, CaDiCaL is started with `-t`, the seconds left plus a margin, so that it stops by itself if Lean's server dies. Its answer at that limit counts as the time limit, not as an error.
   5. **Unchanged:** the CNFs stay byte-identical (the off-switch scripts). The encoder's speed is measured before and after on the milestone 10 machine; the work stops if it is more than 10% slower, pooled.
   6. **Tests:** cancellation during a long encoding; the time limit reached during one; phase 2 of `solve_by_sat!` starting only after phase 1's encoding has stopped; the solver's time limit. Each new safeguard has a mutation check. Decision 3.1's measurement is repeated after the fix.
4. **The display.** The "proof, then fails" display is reproduced with the probe, on the owner's file, before and after decision 3. If it is a separate bug, the work stops and it is reported before any fix.
5. **The documentation says plainly what a user is getting into.** The README and the docstrings of both tactics say:
   - the tactic is resource-intensive: it runs a SAT solver as a separate program, a call can use the processor for its whole time limit and several gigabytes of memory, it has no memory limit of its own, and `solve_by_sat!` can take twice the time;
   - it is not meant to stay in a file: once it has found a proof, replace the call with the "Try this" `exact` term, because every elaboration runs the search again, and an edit above it restarts it;
   - calls in different declarations run at the same time and share the processor;
   - what happens if something goes wrong: the time limit, the heartbeat limit, memory, and, **if Lean's server crashes or is killed, a solver can keep running in the background** until its own time limit (with no limit under `(timeout := 0)`); how to find such a process and stop it.

**10d-fix is accepted when** every test passes, the CNFs are byte-identical, the encoder's speed is within the bound, decision 3.1's measurement shows nothing running after an edit, and the full `run_all` (compiled) exits with status 0. Then the owner's testing goes on.

### 7.6 After 10d-fix: findings 3 to 5, three features for 1.0.0, and 10d-fix-2 (15 December 2026)

**10d-fix record.** NOTES.md ("10d-fix: the first findings") has the details. The stage was checked independently:

- M10_PLAN.md on `m10` has the md5 given;
- the probe's raw samples, recomputed: after an edit, and after a time limit reached during an encoding, the Lean worker's CPU time stops growing within 0.1 to 0.6 s, against 1.1 to 3.1 s before, and no `cadical` is left;
- the encoder's speed, recomputed from the measurement files: 0.995 for the plain encoder, 1.042 and 1.045 for the stoppable one, pooled, with all 100 DIMACS texts identical; the off-switch scripts give byte-identical CNFs;
- the 54 re-elaboration goals all pass, 4 with shorter terms; the owner's goal gets `(expose_names; exact …)`;
- `run_all` exited with status 0, compiled, and differs from 10c's record only by the new tests.

What it found besides: in Lean 4.36, `getConstInfo` on a theorem waits for its proof, and cannot be cancelled. In the owner's file, calls listing `myAddZero` spent their first phase waiting for `myAddZero`'s own call. The compiler and the decoder now read only the type (`getConstVal`). The "proof, then fails" display did not reproduce.

Two things are left over: whether CaDiCaL 2.1.2 started with `-q` still prints `c UNKNOWN` at its `-t` limit was not checked against the real solver (the test used a fake one); and CLAUDE.md gives M10_PLAN's md5 of 7.4.

**The owner accepted 10d-fix and went on testing** (12 to 15 December). His first test file is `eval/m10/owner/Test1.lean` (md5 `eeba08ca5cd074cd341d08e0d85c2415`). `TESTING.md` has findings 3 to 5, with Claude's triage and the owner's decisions:

- **Finding 3, a bug.** On `rw` chains of 4 and 5 rewrites, `solve_by_sat [myAddSucc] (maxNodes := 12) (timeout := 180)` ended at N = 9 (2.8 million clauses) with `resource exhausted (error code: 12, not enough memory)`, twice, with 24 GB of memory available. So did two more calls (`myDistrib`, `myMulAssoc`). The message is the operating system's, it says nothing about what to do, and the summary is lost. The test computer has `vm.overcommit_memory = 0`, the Linux default; every project machine has 1. The likely cause is that starting the solver from a large Lean process is refused.
- **Finding 4, a confusing document.** The README does not say what a long rewriting proof costs (a node per lemma or hypothesis used, about d + 1 per rewrite at depth d), or that splitting it with `have` works. The owner's `myAddAssoc` and `myMulSucc` were proved by `have` chains (2 and 5 calls), but not by one call.
- **Finding 5, a wish accepted for 1.0.0.** The pinned call writes an empty list (`solve_by_sat [] (nodes := 6)`); the README's examples write `[]` too.

**Three features join 1.0.0** (the owner, 15 December 2026). Claude's design (`M10_FEATURES.md` in the claude.ai project) was approved with one change: the export leaves the goal as it is. The design follows (7.6.1 to 7.6.3). A rewrite-only search answering with `rw [...]` went to `LATER.md` (section 4), for after 1.0.0. A document on the encoder, `ENCODER.md`, is written by Claude and joins the repository at the release.

**Rules for the three features.** The CNF does not change: for a given goal, list, N and setting, every CNF stays byte-identical, as the off-switch scripts check. What the user writes changes, so the tests are rewritten first into a form that does not depend on the new syntax, and `run_all` must give the same results before the syntax changes. Every Lean example in the README stays compiled by `Test/Readme.lean`.

#### 7.6.1 The attribute `@[solve_by_sat]`

- **Use.** `@[solve_by_sat]` on a constant adds it to every call where the tag is in scope: `solve_by_sat` uses the tagged constants, `solve_by_sat [h]` the tagged ones and `h`, and `solve_by_sat only [h]` only `h`. `solve_by_sat!` is the same.
- **Scope,** as Lean's own attributes: global; `attribute [local solve_by_sat] c` to the end of the section or file; `@[scoped solve_by_sat]` where the namespace is open; `attribute [-solve_by_sat] c` removes a tag, if Lean 4.36 allows erasing for this kind of attribute.
- **What may be tagged:** any constant the list accepts. A tagged constant the compiler rejects is left out with a note, as a listed one is.
- **The order of H:** the listed constants first, then the tagged ones, by name. The CNF depends on the order, and the import (7.6.3) must rebuild it exactly.
- **Messages.** The summary counts the tagged constants used, and `verbose` lists them. The pinned call lists the constants the proof used, and adds `only` when tagged constants were in scope.
- **The documentation** (the owner's request), in the README's "Before you use it" and both docstrings, beside the warning on resources: every tagged lemma goes into every call where the tag is in scope, whether that call needs it or not; the SAT problem grows quickly with the number of lemmas (roughly with its square, and more with rewriting), so a few tags too many slow every call in a file and can push calls past the time limit; a global tag reaches every file that imports the file; prefer `local` or `scoped` tags, remove tags no longer needed, and use `solve_by_sat only [...]` when a call needs only its own lemmas.
- **Tests:** global, local, scoped and removed tags; `only`; a CNF the same whatever the order of tagging; the pinned call with and without tags, re-elaborated; a tagged constant that is rejected.

#### 7.6.2 Grouped options

The call has three plain options and three groups, **in any order**. Giving an option twice is an error.

| option | values | default | what each value turns on |
| --- | --- | --- | --- |
| `nodes` | a number | the search | one SAT problem for "at most N nodes" |
| `maxNodes` | a number | 10 | the end of the search |
| `timeout` | seconds | 60 | 0: no limit |
| `rewrite` | `false`, `iff`, `true`, `middle`, `liberal` | `true` | `false`: no rewriting; `iff`: `↔` as equations only (`iffEq`); `true`: `iffEq` and rewriting with strict selection (`rewrite`); `middle`: the middle selection (`rewriteMiddle`); `liberal`: the liberal selection (`rewriteLiberal`) |
| `cases` | `false`, `true`, `induction`, `[p₁, …]` | `true` | `false`: no case analysis; `true`: `∨`, `∃` and `False` in hypotheses (`cases`); `induction`: also case analysis and induction on data (`induction`, with its proof fields); `[p₁, …]`: also induction with those principles (`inductionUsing`) |
| `classical` | `false`, `byCases`, `byContra`, `true` | `false` | `byCases`: case splits on a proposition; `byContra`: proof by contradiction; `true`: both |

- **Each group sets its switches as the table says,** and nothing else. The values of `rewrite` and `cases` are ordered from least to most, and each turns on what the ones before it do. In `classical`, `byCases` and `byContra` are independent, and `true` is both.
- **`true` keeps its meaning** where it was valid before: a call written for the defaults is unchanged.
- **`solve_by_sat!`'s second phase** raises `rewrite` from `true` to `middle` and `cases` from `true` to `induction`. Any other value given in the call is kept in both phases.
- **Out of the call, kept as settings:** `eqTrans`, `rewriteSymbols`, `rewriteTrim`, `inductionProofFields` and the single switches (`iffEq`, `rewriteMiddle`, `byCases`, …), as `set_option solve_by_sat.X`, for advanced use and for the tests. The README lists them in one place ("Settings for advanced use").
- **The pinned call** writes the groups whose value differs from what a pasted call would get. A setting that no group expresses is written as `set_option solve_by_sat.X v in` before the call.
- **The changeover, in this order:**
  1. every call option of the old form in a test, `(X := v)`, becomes `set_option solve_by_sat.X v in` before the tactic, by a script (a list of names is written as the setting's string of full names). `classical` keeps its rule. Then `run_all` must give the same results as 10d-fix's record, with no difference other than times and positions;
  2. then the new syntax, with the old single switches removed from the call; the README, the docstrings and the "Try this" texts follow.
- **Tests:** every value of every group gives the switches of the table; any order; a repeated option is an error; `solve_by_sat!`'s raising; the pinned call of each group, re-elaborated.

#### 7.6.3 Exporting the SAT problem, and checking a solution

Two tactics beside the main one, on the same compiler, encoder and decoder:

```lean
example … := by
  solve_by_sat_export "goal.cnf" [h₁, h₂] (nodes := 9)
  sorry
-- outside Lean: any SAT solver, for example  kissat goal.cnf > goal.sol
example … := by solve_by_sat_import "goal.sol" [h₁, h₂] (nodes := 9)
```

- **`solve_by_sat_export "path" [...] (nodes := N) (options…)`.** `nodes` is required. The list, `only`, the tags and the options are as in the main tactic. It writes the problem in DIMACS format, with comment lines at the top: the package's version, N, the options, the lemmas in order, the counts, and a fingerprint of the clauses (a 64-bit hash of the clause lines). It reports the counts and the file's size, and **leaves the goal as it was**, so that the user goes on with other tactics, or `sorry`. When the early exit applies (no proof of any size), it writes nothing and says so.
- **`solve_by_sat_import "path" [...] (nodes := N) (options…)`,** with the same arguments as the export. It builds the same SAT problem again; the encoding is deterministic. It reads the solver's output in the format of the SAT competitions (`s SATISFIABLE`, then `v` lines), or a bare list of literals.
  - **It checks the assignment against every clause.** If a clause is not satisfied, or a variable is missing, it stops with a message that the assignment does not satisfy the SAT problem built from this call, and lists what could differ: the lemmas, the tags in scope, N, the options, the package's version.
  - Otherwise it builds the proof as the main tactic does, the kernel checks it, and it offers "Try this": the `exact` term, and the pinned main call.
  - `s UNSATISFIABLE` gives "the solver reports that no proof with at most N nodes exists in the class", and says that the tactic cannot check that answer.
- **Paths** are relative to the directory Lean runs in (to be checked and documented); an absolute path always works. An existing file is overwritten. The README says how large the file can be (tens of megabytes at a few million clauses).
- **Tests:** export, then import of a small goal, solved by the bundled CaDiCaL in the test; exporting twice gives the same file; the goal is unchanged after the export; an assignment that breaks one clause is refused; a solution of another N is refused; an UNSATISFIABLE file; the early exit.

#### 7.6.4 Decisions on the findings (the owner, 14 December 2026)

1. **Finding 3.**
   1. Reproduce it on the milestone 10 machine with `vm.overcommit_memory` set to 0 for the test, find which system call fails, and record the worker's memory at that moment.
   2. Every error while solving (writing the problem, starting or reading the solver) ends the call with the summary and a message that names the N and the stage and says what to do. A test injects such an error.
   3. If the cause is the solver's start, propose a way to start it that a large process can use under the default setting, with the evidence, **for the owner's decision; it is not built in this stage.** A Troubleshooting entry explains the message, splitting the goal, and the setting.
2. **Finding 4.** A tip near the top of the README's Tips: roughly what a proof costs in nodes, that one call past about 7 or 8 nodes with rewriting is often slow, and to split long chains of rewrites with `have`, with a self-contained example checked in `Test/Readme.lean` (one call fails or reaches the limit, the split succeeds). The "no proof" and time-limit entries of Troubleshooting point to it.
3. **Finding 5.** The pinned call leaves out an empty list, in both tactics; it always pins `(nodes := k)`. The README's examples and the docstrings leave out `[]` where the list is empty, and say once that the list may be left out. A test re-elaborates a pinned call with no list, in both tactics.

#### 7.6.5 Can one call find a chain of four or five rewrites? (pre-registered)

The owner wants to know. A measurement, with no change to the tactic for it:

- **Group W:** the `succ` cases of four of the owner's goals, each stated as a theorem with its induction hypothesis as a hypothesis, over the definitions and proved lemmas of `eval/m10/owner/Test1.lean`, with the lemmas of the owner's own calls:

  | goal | lemmas | the owner's `rw` chain |
  | --- | --- | --- |
  | W1 `myAddAssoc` | `myAddSucc` | 4 rewrites |
  | W2 `myMulSucc` | `mySuccMul`, `myAddSucc`, `myAddAssoc`, `myAddComm` | 8 rewrites |
  | W3 `myDistrib` | `myAddSucc`, `myMulSucc`, `myAddAssoc` | 5 rewrites |
  | W4 `myMulAssoc` | `myMulSucc`, `myDistrib` | 4 rewrites |

- **The setting:** the defaults, with `(maxNodes := 14) (timeout := 900)`; on the milestone 10 machine, compiled (`lake lean`), one goal at a time, under the 24 GB cap; `vm.overcommit_memory = 1`, as the machine keeps it.
- **Recorded,** per goal and per N: the clauses, the time, the answer, and the peak memory; and where each search ended (a proof, a time limit, memory, or an error).
- **No stop rule** but a decoder failure or an internal error. The report states the facts, and the owner decides what follows (for example `LATER.md` section 4).

**10d-fix-2 is accepted when** every test passes, the CNFs are byte-identical, the changeover's `run_all` equals 10d-fix's record, and the full `run_all` (compiled) exits with status 0. Then the owner tests again, on the new syntax.

### 7.7 After 10d-fix-2: the solver started without a fork, and 10d-fix-3 (15 December 2026)

**10d-fix-2 record.** NOTES.md ("10d-fix-2: findings 3 to 5 and the features") has the details. The stage was checked independently:

- M10_PLAN.md on `m10` has the md5 given, and `eval/m10/owner/Test1.lean` has its md5;
- the changeover (`6a02f6e`) changed nothing in `SolveBySat/`, and its `run_all` (`eval/m10/run_all_fix2_tests.log`) has 0 normalised differences from 10d-fix's record;
- the final `run_all` (`eval/m10/run_all_10dfix2.log`) exited with status 0; its 58 differences from the changeover's come from the new tests, the phase-2 label and the README check's count; after it, only a docstring and a README line changed (22 MB per million clauses, measured);
- the compiler's change is confined to tagged constants, and the off-switches are byte-identical;
- the import checks every clause, with a mutation check;
- `eval/m10/fix2/CHAINS.md` regenerates byte-identically;
- CaDiCaL 2.1.2 started with `-q -t 1` prints `c UNKNOWN` and exits with status 0, as 10d-fix assumed.

What it found:

- **Finding 3 did not reproduce** on the milestone 10 machine, at either setting of `vm.overcommit_memory`, in `lake lean` or the editor, even with three calls at once (the worker reserved up to 25.4 GB, with 2.6 GB resident). **The mechanism is shown** (`eval/m10/fix2/forktest.txt`): with the setting at 0, a fork fails with ENOMEM once the process has reserved more than memory and swap together (it succeeded at 30 and 31 GiB, and failed at 40 and 48 GiB, on 31 GiB with no swap); with 1, it always succeeds. Lean 4.36's `IO.Process.spawn` forks. Every error while solving now ends with N, the stage, what to do and the summary.
- **Chains of rewrites (7.6.5):** W1 (4 rewrites) proved at N = 9 in 138 s and W4 (4) at N = 9 in 186 s; W2 (8) and W3 (5) reached the 900 s limit at N = 9 and 10 (6.8 and 7.3 million clauses). Peak memory 2.0 to 2.6 GB. So one call finds four rewrites given about 3 minutes, not within the default 60 s, and not five.
- **Deviations, accepted** (the owner, 15 December 2026, as Claude recommended):
  - `solve_by_sat!` runs phase 2 after an error in phase 1, since phase 2 starts again from the smallest N;
  - phase 2 is skipped when neither `rewrite` nor `cases` is `true`, since it would change nothing;
  - a listed constant the compiler rejects is still an error; only a tagged one is left out with a note (7.6.1 assumed both).

**Decision** (the owner, 15 December 2026, as Claude recommended): **the solver is started without a fork,** before the owner tests again.

- **How.** A small C file in the package starts the solver with `posix_spawn`. Its child shares the parent's memory until it runs the solver, so the system charges nothing for the worker's reserved memory, whatever `vm.overcommit_memory` is. Lean calls it through `@[extern]`. Everything else stays as it is: the arguments (`-q`, `-t`), the input file, reading the answer, the exit status, cancellation (SIGTERM, then SIGKILL after 1 s), and reaping the child.
- **Where `posix_spawn` is missing** (Windows), the tactic keeps `IO.Process.spawn`. The README says which platforms use which.
- **The build is the risk.** The C file must be compiled by Lake with the toolchain's own compiler, and linked into the library and into the shared library that the editor loads (`precompileModules`, `--plugin`), with no compiler for the user to install. A fresh project that requires the package from git must build, and prove the quick-start goals, with the solver started the new way. **If the C file cannot be linked into the shared library, or the fresh project cannot build it, the work stops for the owner's decision.**
- **Tests:**
  - every test that runs the solver passes unchanged, including cancellation, the time limit, `-t` and `c UNKNOWN`;
  - a test shows that the solver is started by `posix_spawn` (for example a stage record), and a testing-only switch that restores `IO.Process.spawn` is the mutation check;
  - **a recorded check of finding 3,** with `vm.overcommit_memory = 0` set by the owner: a process that has reserved more than memory and swap (as `forktest.py` does) starts the solver with the new path, and fails with ENOMEM with the old one.
- **The documentation:** the Troubleshooting entry of 10d-fix-2 says that the solver no longer needs a fork, and keeps the message for other errors while solving.

**10d-fix-3 is accepted when** every test passes, the CNFs are byte-identical, the recorded check shows the new path succeeding where the old one fails, the fresh project builds and proves the quick-start goals, and the full `run_all` (compiled) exits with status 0. Then the owner tests again.

### 7.8 After 10d-fix-3: the third round, and 10d-fix-4 with long runs (21 December 2026)

**10d-fix-3 record.** NOTES.md ("10d-fix-3: the solver without a fork") has the details. The stage was checked independently:

- M10_PLAN.md on `m10` has the md5 given;
- `run_all` exited with status 0, compiled (`eval/m10/run_all_10dfix3.log`, tree `5d4723c`); against 10d-fix-2's record, the only difference is the new `Test/M10Spawn.lean` section;
- the recorded check (`eval/m10/fix3/spawncheck_oc0.txt`, `spawncheck_oc1.txt`): at `vm.overcommit_memory = 0`, with 40 and 48 GiB reserved, `posix_spawn` starts the solver and gets both answers, and `IO.Process.spawn` fails with finding 3's message; at 1, both succeed;
- a fresh project that requires the package from git builds with nothing beyond elan (1 min 16 s, 120 MB), and proves the README's quick-start goals in `lake lean` and in the editor, with the solver started by `posix_spawn`;
- `SolveBySat/c/spawn.c` declares its POSIX functions and constants itself, because the toolchain's `clang` sees no system headers; its constants are right for x86-64 and arm64 Linux and for macOS.

**Deviations, accepted** (the owner, 20 December 2026, as Claude recommended): the nine of NOTES.md, with these follow-ups.

1. **A bare `lake env lean`.** The C code is linked only into the library's static and shared libraries (`moreLinkObjs`), so `lake env lean` without `--plugin` cannot start the solver at all. The README (Installation) said that it runs the tactic about 50 times slower. 10d-fix-4 finds what a user sees there, makes the message say what to do if it can, and corrects the README.
2. **`eval/m10/fix3/reserve.c`,** which `lakefile.lean` names for the testing-only `m10_spawncheck`, moves under `Test/`. The merge keeps only reports under `eval/`, and must not leave the lakefile naming a missing file.
3. **System settings** (such as `vm.overcommit_memory`) are changed only by the owner, or with his leave recorded in NOTES.md.
4. **Other platforms.** The C file's macOS branch and its fallback for other systems have never been compiled, and Linux on arm64 has not been built. At 10e, before the tag, a GitHub Actions workflow started by hand builds a fresh project and proves the quick-start goals on macOS (arm64), Linux (arm64) and Windows. A failure is reported for the owner's decision before the release.

**The third round** (20 and 21 December 2026). The owner tested with `eval/m10/owner/Test2.lean` (md5 `7ecd968cbbfca02c0acaf8aa7038e76a`, as of 21 December). `TESTING.md` has findings 6 to 11, with Claude's triage and the owner's decisions. None is a bug in the tactic.

- **6. A goal stated with the owner's own definition** (`myLeq a b := ∃ c, b = myAdd a c`) is not unfolded (a stated limitation). `unfold myLeq` before the call works. Not in 1.0.0: the owner wants the solver to choose where to unfold (`LATER.md` section 6). The README gains a tip.
- **7. Goals true by `rfl`** are not proved (stated: "Computation"). Not in 1.0.0, including a `rfl` first step. The owner notes that the solver could perform computation non-deterministically (`LATER.md` section 5).
- **8. Constructor facts** (`succ x ≠ zero`, `succ x = succ y → x = y`) are not available (not stated). Generating them goes to `LATER.md` section 7. The README gains a row in "What it cannot prove" and a tip.
- **9. Chains of rewrites** still fail at the default limit (stated). `only` helps: `solve_by_sat only [myAddSucc, mySuccInj]` proves `my_add_right_cancel`'s `succ` case. No change.
- **10. `∃ a b : Int, a + b = 5`** needs arithmetic (stated). No change.
- **11. Three theorems the owner could not prove.** With Claude's calls, `my_mul_ne_zero` (`only [my_mul_eq_zero]`) and `my_mul_right_eq_self` (`only [my_mul_left_cancel, myMulOne]`) are proved at once. `my_mul_left_cancel` goes into the long runs.

**Decision** (the owner, 21 December 2026): **10d-fix-4** makes the follow-ups and the README changes (7.8.1), and runs the owner's failed goals with time limits of hours (7.8.2). The owner wants to see whether one call finds long proofs given time, although the answer will not change 1.0.0.

#### 7.8.1 The fixes

1. **Checks first,** in Lean, at the default limits, each recorded with its messages:
   - **Q1:** Claude's proof of `my_mul_left_cancel` (`TESTING.md` finding 11) compiles in place of the `sorry` in `Test2.lean`;
   - **Q2:** `solve_by_sat only [myNat.succ.inj]` is accepted and proves `succ m = succ n → m = n` over `Test2.lean`'s `myNat`;
   - **Q3:** `myPow.eq_1` and `myPow.eq_2` are accepted when listed (Lean makes them on demand), and `solve_by_sat only [myPow.eq_1]` proves `myPow a zero = succ zero`;
   - **Q4:** a listed lemma `myLeq a b ↔ ∃ c, b = myAdd a c`, proved by `Iff.rfl`, lets the owner's call prove `my_one_le_of_ne_zero`'s `succ` case without `unfold`; and likewise two lemmas proved by `id`, one in each direction.
2. **The README.**
   - "What it cannot prove" gains a row, "Constructor facts" (`succ x ≠ zero`, `succ x = succ y → x = y`: `cases` on an equation between constructors uses `noConfusion`, which needs a motive).
   - Tips gain "Your own definitions" (`unfold D` before the call, or `unfold D at h`; with Q4's lemmas if Q4 holds), "Constructor facts" (prove and tag `succ x ≠ zero`; list `T.C.inj` if Q2 holds), and "A definition's equations" (list `f.eq_1`, … if Q3 holds). A tip whose check fails is left out, and the result recorded.
   - Installation and Troubleshooting say what a bare `lake env lean` does now (follow-up 1).

   Each new Lean block is compiled by `Test/Readme.lean`.
3. **A bare `lake env lean`** (follow-up 1). Reproduce it on a file with a quick-start goal, and record the message. If the tactic can tell, before it starts the solver, that the C functions are missing, it says to run it in the editor, with `lake build` or with `lake lean`, with a test. Otherwise the Troubleshooting entry quotes the message. Nothing else changes.
4. **`reserve.c`** moves under `Test/` (follow-up 2), and `lake build m10_spawncheck` still builds.

#### 7.8.2 Long runs on the owner's goals (pre-registered)

A measurement, with no change to the tactic for it.

- **The goal files.** One Lean file per goal, made from `eval/m10/owner/Test2.lean` (md5 `7ecd968cbbfca02c0acaf8aa7038e76a`): every line before the goal's theorem as it is, then `set_option maxHeartbeats 0`, then the theorem as the owner wrote it with the call in place of the tactics the table names, and nothing after the theorem. For group C, the file has Q1's proof in place of the `sorry`. The tags in scope are the owner's. Each file must elaborate with `sorry` in place of the call, with no other error, before any run.
- **Group L:** the owner's failed calls, with the lemmas a proof needs. The calls marked * give lemmas that the owner's calls lacked.

  | id | theorem | the call replaces (lines of `Test2.lean`) | call |
  | --- | --- | --- | --- |
  | L1 | `myAddAssoc` | the `succ` case's tactics (56 to 60) | `solve_by_sat [myAddSucc]` |
  | L2 | `myMulSucc` | the `succ` case's tactics (103 to 117) | `solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm]` |
  | L3 | `myDistrib` | the `succ` case's tactics (130, 131) | `solve_by_sat [myAddSucc, myMulSucc, myAddAssoc]` |
  | L4 | `myRightDistrib` | the theorem's tactics (134, 135) | `solve_by_sat [myMulComm, myDistrib]` |
  | L5 | `myMulAssoc` | the `succ` case's tactics (141, 142) | `solve_by_sat [myMulSucc, myDistrib]` |
  | L6 | `my_mul_right_eq_one` | the tactics after `rcases s with ⟨d, hd⟩` (231 to 234) | `solve_by_sat [mySuccAdd]` |
  | L7 | `my_pow_one` | the theorem's tactics (275 to 277) | `solve_by_sat [mySuccMul, myZeroMul]` |
  | L8 | `my_one_pow` | the `succ` case's tactics (284 to 288) | `solve_by_sat [mySuccMul, myZeroMul]` * |
  | L9 | `my_pow_two` | the theorem's tactics (291, 292) | `solve_by_sat [mySuccMul, myZeroMul]` * |
  | L10 | `my_pow_add` | the `succ` case's tactics (298, 299) | `solve_by_sat [myAddSucc, myPowSucc, myMulAssoc]` |
  | L11 | `my_mul_pow` | the `zero` case's tactics (303, 304) | `solve_by_sat [mySuccMul, myZeroMul]` * |
  | L12 | `my_mul_pow` | the `succ` case's tactics after its `rw` (306, 307) | `solve_by_sat [myMulComm, myMulAssoc]` |
  | L13 | `my_pow_pow` | the `succ` case's tactics (313, 314) | `solve_by_sat [myPowSucc, myMulSucc, my_pow_add]` |
  | L14 | `my_add_sq` | the tactics after the four `rw` lines (322, 323) | `solve_by_sat [myAddAssoc, myAddComm]` |

  L1, L2, L3 and L5 are the goals of 7.6.5's W1, W2, W3 and W4, now with the owner's tags in scope.

  **Excluded:** the owner's failed calls that need something outside the class, or a lemma that is neither listed nor tagged:
  - `∃ a b : Int, a + b = 5` (arithmetic);
  - the cases of `mySuccNeqZero` and `mySuccInj` (constructor facts, finding 8);
  - `myPowZero` and `myPowSucc` (no lemma about `myPow` is in scope);
  - `my_pow_one`, `my_pow_two`, `my_mul_pow`'s `zero` case and `my_one_pow` without lemmas, and `my_one_pow`'s `succ` case with `[myPowSucc]` or `[myPow.eq_1, myPow.eq_2]` (each needs `mySuccMul` and `myZeroMul`, which L7 to L9 and L11 give);
  - the bare calls on `my_add_right_eq_self` (needs `myAddComm`), `my_add_right_eq_zero`'s `succ` case (`myAddSucc`), `my_mul_eq_zero` (case analysis on `b`, `myMulSucc` and `my_add_left_eq_zero`) and `my_mul_ne_zero` (`my_mul_eq_zero`). The owner proved each once the lemmas were given.
- **Group C:** `my_mul_left_cancel`, over Q1's proof. Each call replaces one step, and the rest of the proof is as Claude wrote it.

  | id | the call replaces | call |
  | --- | --- | --- |
  | C1 | `zero` case, `succ d`: the term of `have h'` | `by solve_by_sat` |
  | C2 | `zero` case, `succ d`: the `cases …` block after `have h'` | `solve_by_sat [my_mul_eq_zero]` |
  | C3 | `succ n` case, `zero`: the term of `have h'` | `by solve_by_sat` |
  | C4 | `succ n` case, `zero`: the `cases …` block after `have h'` | `solve_by_sat [my_mul_eq_zero]` |
  | C5 | `succ n` case, `succ d`: the term of `have h'` | `by solve_by_sat [myMulSucc]` |
  | C6 | `succ n` case, `succ d`: the final `exact` | `solve_by_sat` |
  | C7 | the `zero` case's tactics | `solve_by_sat! [my_mul_eq_zero]` |
  | C8 | the `succ n ih` case's tactics | `solve_by_sat! [my_mul_eq_zero, myMulSucc]` |
  | C9 | the theorem's tactics | `solve_by_sat! [my_mul_eq_zero, myMulSucc]` |
  | C10 | the theorem's tactics, with the statement `(a : ℕ) (ha : a ≠ zero) : ∀ b c, myMul a b = myMul a c → b = c` | `solve_by_sat! [my_mul_eq_zero, myMulSucc]` |

- **Settings.** On the milestone 10 machine, compiled (`lake lean` on each goal file), one run at a time, under the 24 GB cap with `MemorySwapMax=0`, and `vm.overcommit_memory = 1`.
  - **Group L,** in two phases:
    1. **the search:** the call with `(maxNodes := 16) (timeout := 3600)`;
    2. **one shot,** only if the search stopped at its time limit at N = k: the call with `(nodes := k + 2) (timeout := 10800)`. One SAT problem holds every proof of at most k + 2 nodes, so the solver need not refute the smaller N first. It is not run after a proof, a certified "no proof ≤ 16", or a memory crash.
  - **Group C:** C1 to C6 with `(maxNodes := 16) (timeout := 3600)`; C7 to C10 with `(maxNodes := 16) (timeout := 7200)`, since each of `solve_by_sat!`'s phases has the full limit.
  - **The worst case is 78 hours:** group L 14 × 4 h, C1 to C6 6 × 1 h, C7 to C10 4 × 4 h. No pilot is needed. A status file is pushed after each goal.
- **Recorded:**
  - per goal, phase and N: the clauses, the encoding and solving times, and the answer;
  - per goal and phase: where it ended (a proof, "no proof ≤ N", the time limit at N, memory, or an error), the total time, and the peak memory (the cgroup's);
  - for a proof: its N, whether it is certified minimal, the pinned call and the `exact` term from "Try this", and whether the `exact` term, pasted in place of the call, compiles (`lake lean`).
- **Stop rules:** a decoder failure, an internal error, or an error while solving other than memory. Nothing else stops the runs.
- **The report** `eval/m10/long/LONG.md`, from the data files alone, regenerating byte-identically. It states the facts per goal, and sets L1, L2, L3 and L5 beside 7.6.5's W1 to W4.

**10d-fix-4 is accepted when** Q1 to Q4 are recorded, every test passes, the README check passes, the full `run_all` (compiled) exits with status 0, and the long runs are complete with their report. Then the owner decides whether to test further or to go on to 10e.

### 7.9 After 10d-fix-4: the end of 10d, and 10e (24 December 2026)

**10d-fix-4 record.** NOTES.md ("10d-fix-4: the third round's fixes, and long runs") and `eval/m10/long/LONG.md` have the details. The stage was checked independently:

- M10_PLAN.md on `m10` has the md5 given, and `eval/m10/owner/Test2.lean` has its md5;
- the 24 goal files match 7.8.2: every line before the theorem as in `Test2.lean`, then `set_option maxHeartbeats 0`, the call in place of exactly the lines named, and the rest of the theorem as the owner wrote it;
- `LONG.md` regenerates byte-identically; every outcome recomputes from `results.jsonl`; every answer before the end of a search is "no proof"; and the one-shot phase ran only after a time limit at N = k, at k + 2;
- Q1 to Q4 hold (`eval/m10/fix4/checks.txt`), and the README's row "Constructor facts" and its three new tips match them;
- under a bare `lake env lean`, Lean used to abort (exit status 134) at the first call; the call now ends with an error that says how to run the tactic compiled, and Lean keeps running (`Test/M10Native.lean`, `Test/m10_native.sh`, with a mutation check);
- `reserve.c` is now `Test/c/m10_reserve.c`;
- `run_all` exited with status 0, compiled (`eval/m10/run_all_10dfix4.log`, tree `ad5490c`); against 10d-fix-3's record, the only differences are the new tests and the README's block count (18 to 21).

What the long runs found (46.5 hours, no stop, peak memory 7.3 GiB, the largest SAT problem 23.4 million clauses):

| group | proved | how |
| --- | --- | --- |
| L (14 calls) | 8 | L1, L4, L5 and L6 at N = 9, and L14 at N = 7, by the search (8 to 42 min, minimal); L7 and L8 at N = 11, and L13 at N = 10, by the one shot (21 to 69 min, not certified minimal) |
| C (10 calls) | 6 | C1 to C6, the steps of `my_mul_left_cancel`, at N = 3 to 7 (each under 2 min) |

- L2, L3, L9, L10, L11 and L12 reached the time limit in both phases. C7 to C10 (`solve_by_sat!` on the cases and on the whole proof) reached it at N = 9 in both of their phases.
- Time, not memory, is the limit. The owner's tags in scope make the calls slower than 7.6.5's: L1 took 544 s, against W1's 138 s.
- **Most of a search's time goes into its last refutation** (Claude's observation). In all 8 proofs found by a search, the answer "no proof" at N = k − 1 took longer than finding the proof at k (L6: 1,865 s against 415 s). Near N = 8, each extra node multiplies a refutation's time by about 5 to 10. One call with `(nodes := N)` and a generous N skips the refutations, at the cost of minimality: it found three of the eight proofs.

**Deviations, accepted** (the owner, 24 December 2026, as Claude recommended): those of NOTES.md. Among them: under a bare `lake env lean`, an error rather than a fall back to `IO.Process.spawn`; and three faults in the driver's records, which change no result.

**Decisions** (the owner, 24 December 2026, as Claude recommended):

1. **10d ends, and 10e begins.** The owner's aim is to release on 28 December 2026.
2. **The README gains a tip:** for a long proof, one call with a generous `(nodes := N)` and a long `(timeout := …)` in place of the search, with the long runs' numbers.
3. **A platform that fails 10e-1's check is not fixed for 1.0.0.** The README says that 1.0.0 is tested on Linux (x86-64), and names the platform as not yet supported; a fix waits for 1.0.1.
4. **`TESTING.md`** moves to `eval/m10/TESTING.md` at the merge.
5. **The unreachable "not certified minimal" summary line** stays as it is: no change to the code at the release, for no gain to users.
6. **`ENCODER.md`,** written by Claude and read by the owner before the release, joins the repository. It must be enough on its own for a reader who wants to understand how the tactic builds its SAT problem. The owner's design note of November 2026 does not join the repository.

**10e, in two stages.** This replaces section 6's list.

- **10e-1, the last checks.**
  1. The package's version becomes 1.0.0, in `lakefile.lean` and wherever the tactic writes it (the export's comments).
  2. The README tip of decision 2, in prose, with no new Lean block.
  3. **`ENCODER.md`'s worked example** (its section 12) is checked against the encoder: the forest, the node bounds, the model, the proof, and the second version's answers. Both examples are compiled in a test file in `run_all`, and the cells marked "measured" are filled in. A claim of the document that the encoder contradicts is reported for Claude to correct, and is not changed by Claude Code.
  4. **The platform check:** a GitHub Actions workflow, started by hand, on macOS (arm64), Linux (arm64), Windows, and Linux (x86-64) as the control. On each, a fresh project on Lean 4.36.0 that requires the package from git at the pushed commit must build with nothing but elan, and prove the README's quick-start goals with `lake lean`. The logs are kept. A failure is reported with its cause, and not fixed (decision 3).
  5. The full `run_all`, compiled.
- **10e-2, the release.**
  1. `SPEC.md`, revised for milestone 10 by Claude, and the final `ENCODER.md`, at the root.
  2. The README's installation names `v1.0.0`, and states the platforms as 10e-1 found them.
  3. `TESTING.md` moves (decision 4).
  4. `m10` is tagged `m10-data` and true-merged into `main`, as for milestones 8 and 9; the bulk data stays on the tag.
  5. `run_all` on the merged tree.
  6. `main` is tagged `v1.0.0`, with release notes. A fresh project with `@ "v1.0.0"` builds and proves the quick-start goals.

**10e-1 is accepted when** the version is 1.0.0, the README check passes, the worked example is checked and its numbers filled in, the platform check has run on all four platforms with its logs kept, and the full `run_all` (compiled) exits with status 0.

### 7.10 After 10e-1: the release (24 December 2026)

**10e-1 record.** NOTES.md ("10e-1: the last checks") has the details. The stage was checked independently:

- M10_PLAN.md on `m10` has the md5 given;
- the version is 1.0.0 in `lakefile.lean` and in `packageVersion`, which `Test/M10Export.lean` checks agree;
- the README tip on one call with a generous `(nodes := N)` reads as 7.9 decided, and `Test/readme_check.py` passes;
- `Test/Encoder.lean` compiles `ENCODER.md`'s two examples verbatim, guards their messages, and checks that they are the document's; `eval/m10/encoder/example.txt` confirms the forest, the node bounds, the model and the second version's answers, and the clauses per family sum to the total (5,125 at N = 4);
- `run_all` exited with status 0, compiled (`eval/m10/run_all_10e1.log`, tree `69a88da`); against 10d-fix-4's record, the only difference is the new `Test/Encoder.lean` section.

What it found:

- **Platforms** (`eval/m10/platforms/PLATFORMS.md`): a fresh project that requires the package from git builds with nothing but elan and proves the README's quick-start goals on Linux x86-64, Linux arm64 and macOS arm64. **On Windows the package does not build:** with `precompileModules`, Lake links one DLL per module, and the one for `SolveBySat.Solver` lacks the four functions of `spawn.c`, which a Windows DLL may not leave undefined.
- **`ENCODER.md`:** seven statements that the encoder contradicted, listed in NOTES.md, all valid. Claude corrected them and added what the encoder's data showed: frame pruning in the example, its counts of objects and candidates, and that without decomposition the second version becomes satisfiable, as it would under the first design.

**Deviations, accepted** (the owner, 24 December 2026, as Claude recommended):

- the workflow file was first pushed to `main` (`367a2fb`), because GitHub starts a workflow by hand only if its file is on the default branch; `m10`'s copy was corrected afterwards, so the merge takes `m10`'s;
- `macos-15` in place of `macos-14`, which GitHub no longer runs (both arm64);
- `run_all` ran its independent sections in parallel (`Test/run_all_par.py`). The release record on the merged tree uses the standard `Test/run_all.sh`.

**Decisions** (the owner, 24 December 2026):

1. **10e-1 is accepted.**
2. **Windows is not supported in 1.0.0** (7.9, decision 3). The README says so; a fix is planned for 1.0.1 (`LATER.md` section 8).
3. **`ENCODER.md` is final** (md5 `381b9fe47304e7599ef49e1874c86993`). The owner read it and accepts it.
4. **`SPEC.md` is revised for milestone 10** by Claude (md5 `c2c88bf3f70e5ab86f84aa933ddc1dcf`), and the owner accepts it. It adds section 3.1 (the tactic around the encoder, with the native code, the start of the solver and the platforms) and section 9.8 (milestone 10's evaluations), and updates sections 1 to 3, 5.3, 8, 9.1 to 9.4, 10 and 11.

**The end of milestone 10, and of the project.**

- **On `m10`:** the README's installation names `v1.0.0` and states the platforms; `TESTING.md` moves to `eval/m10/TESTING.md`; CLAUDE.md is updated. The head of `m10` is tagged `m10-data`, and `m10` takes no more commits.
- **The merge.** `m10-data` is merged into `main` by a true merge, as for milestones 8 and 9, so that every commit that NOTES.md and the reports cite stays reachable. The kept files are:
  - outside `eval/`, everything;
  - in `eval/m10/`: the reports and the `report.py` files that write them (`FINAL.md`, `fix2/CHAINS.md`, `long/LONG.md`); `platforms/PLATFORMS.md`; `encoder/`; `owner/`; `TESTING.md`; `fix4/checks.txt`; the files SPEC.md cites (`fix2/forktest.txt`, `fix3/spawncheck_oc0.txt` and `spawncheck_oc1.txt`); `run_all_10e1.log`; and the fixtures that `Test/run_all.sh` reads.

  Every other file under `eval/m10/` stays only on `m10-data`, where each report regenerates.
- **The release record:** the standard `Test/run_all.sh` on the merged tree, with its exit status.
- **The release:** `main` is tagged `v1.0.0`, annotated, with the release notes, and a GitHub release is made from the tag. A fresh project that requires `@ "v1.0.0"` builds and proves the quick-start goals on the milestone 10 machine, and the platform workflow runs at `v1.0.0`; the results are recorded after the tag.
