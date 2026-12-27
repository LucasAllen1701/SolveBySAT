# SolveBySAT: notes for Claude Code

A Lean 4 tactic, `solve_by_sat`, that searches for small backward-chaining proofs by reduction to SAT.
**The project is complete: released as 1.0.0 (tag `v1.0.0`), with milestones 0 to 10 done** (M10_PLAN 7.10). **Start with
`HANDOFF.md`:** the state, how the work is done, the standing rules and what comes next. Work set aside is in
`LATER.md`; its section 8 plans the Windows fix for 1.0.1.

| file | what it is |
| --- | --- |
| `HANDOFF.md` | read first: the state of the project, how its work is done, its rules and lessons |
| `LATER.md` | the work set aside, why, and the suggested order |
| `README.md` | the user guide |
| `ENCODER.md` | how the SAT problem is built |
| `SPEC.md` | the specification, as built, with every evaluation |
| `NOTES.md` | every deviation and decision, milestone by milestone: read a stage's section before touching its code |
| `EVAL_PLAN.md`, `M8_PLAN.md`, `M9_PLAN.md`, `M9_DESIGN.md`, `M10_PLAN.md` | the milestones' plans, all closed |
| `EVAL.md` | milestone 7's report |

Since 28 December 2026 the repository is the authority for every document (`HANDOFF.md`, `LATER.md`, `SPEC.md`,
`ENCODER.md`, the plans): revise them here, with the owner's decision recorded in `NOTES.md`. The owner's claude.ai
project keeps the history up to the release. The Python prototype in `reference/` is the authority for
SPEC §5 and §6.1–6.8 where they disagree.

## Rules that still apply

- State the plan in a few lines, implement it, run its tests and `Test/run_all.sh`, show the output, then stop and wait
  for the owner. Commit or push only when asked. Do not widen the scope of SPEC §2.
- Lean core and Std only (no Mathlib). Check every Lean API name against the pinned toolchain (4.36.0).
- If the decoder fails on a satisfiable CNF, it is a bug in the compiler or encoder: find it, do not work around it.
- Never weaken or delete a test to make it pass.
- **Tests set their options explicitly** (M9_PLAN 6.14): no test, script or harness path relies on a tactic default. A
  Lean test file starts with `import Test.Pin` and a `pin_option solve_by_sat.X v` line per option; other options are
  set with `set_option solve_by_sat.X v in`; an executable passes `SolveBySat.Pin.m9Off` (or `{ m9Off with … }`) to
  `compile`, never `{}`. A new option gets a pin in every file. Only `Test/M9Defaults.lean` tests the defaults.
- **Change a document and its test together:** `README.md`'s Lean blocks are in `Test/Readme.lean`, verbatim and in
  order (`Test/readme_check.py`); `ENCODER.md`'s section 12 is in `Test/Encoder.lean`. The version is in `lakefile.lean`
  and in `packageVersion` (`Tactic.lean`); `Test/M10Export.lean` checks that they agree.
- Record every deviation in `NOTES.md`; end each stage's notes with a "Regression" line.
- **System settings** (such as `vm.overcommit_memory`) are changed only by the owner, or with their leave recorded in
  `NOTES.md` (M10_PLAN 7.8).
- **Archives:** never commit to the branches `eval-m7`, `m8`, `m9` and `m10`; never move or delete a pushed tag.
- Evaluations: filters, seeds, samples and limits are pre-registered in `NOTES.md` and not changed after seeing results;
  a decoder failure or a stop rule stops the run.

## Build and test

```sh
lake build SolveBySat SolveBySat:shared   # the library and its shared library (the first alone does not relink the .so)
Test/run_all.sh                           # every acceptance test, the Lean tests compiled (about 1.5 h)
setsid nohup Test/m10_runall.sh LOG > /dev/null 2>&1 &             # the same, detached; LOG ends with its exit status
setsid nohup python3 Test/run_all_par.py LOG > /dev/null 2>&1 &    # its independent sections in parallel (about 45 min)
python3 Test/m10_logcmp.py OLD.log NEW.log   # two run_all logs, times and source positions normalized
lake lean FILE                            # one file, compiled
lake env lean --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so FILE   # the same, without rebuilding
gh workflow run platforms.yml -f rev=REV  # the platform check on GitHub: a fresh project that requires REV
```

- **A bare `lake env lean FILE` does not load the native code**: the tactic ends the call with an error (10d-fix-4).
  Heartbeat limits in the tests are compiled counts.
- **The platform workflow** (`.github/workflows/platforms.yml`, by hand only) must pass on Linux x86-64, Linux arm64 and
  macOS arm64. Windows fails in 1.0.0: a per-module DLL cannot leave `spawn.c`'s symbols undefined
  (`eval/m10/platforms/PLATFORMS.md`). GitHub starts it only from the file on the default branch.
- The commands of each stage's tests and evaluations are in `NOTES.md`, and in `CLAUDE.md` on tag `m10-data` before its
  last commit (`git show m10-data~1:CLAUDE.md`).

## Layout and where the data lives

- `SolveBySat/`: the tactic (SPEC §3), with the C file `SolveBySat/c/spawn.c`, which starts the solver (`posix_spawn`;
  it declares its own POSIX prototypes, because the toolchain's `clang` has no system headers).
- `Test/`: the acceptance tests, the evaluation harness (`Eval*.lean`, `M8*.lean`, `eval_driver.py`), the stage
  drivers (`m8*`, `m9*`, `m10*`), the benchmarks (`MathBench*.lean`) and the pins (`Pin.lean`).
- `eval/` on `main` holds only the reports, their `report.py` files, a few records and the tests' fixtures:
  **`eval/README.md`** lists them, and has the commands that regenerate each report.
- **All the data is on annotated tags:** `m7-data`, `m8-data`, `m9-data`, `m10-data` (milestones 7 to 10). Commands that
  set up, run or report an evaluation need the data: run them in a worktree of the tag, for example
  `git worktree add ../m10-data m10-data`. On `main` a `report.py` without its data says which tag has it and exits 1,
  writing nothing.

## The defaults

`iffEq`, `rewrite` (strict, with `eqTrans` and `rewriteTrim`), `cases`, `nodeBounds` and `exclusivePairs` are on;
`rewriteMiddle`, `rewriteLiberal`, `induction`, `byCases` and `byContra` are off; `maxNodes` 10, `timeout` 60 s,
`feedback` and `suggest` on. `byCases` and `byContra` make proofs classical. The harness's own default for every flag is
**off** (`SOLVE_BY_SAT_EVAL_FLAGS` sets them).

## The machine, for tests and evaluations

- The milestone 10 machine: Intel Core i5-10400 (6 cores, 12 threads), 31 GiB of memory, no swap, Arch Linux, elan with
  Lean 4.36.0 and its CaDiCaL 2.1.2 (a system `cadical` on `PATH` is not used). `vm.overcommit_memory = 1`, and the
  memory controller delegated to the user session. Earlier machines: NOTES.md, "7b: full run on the test machine", "9b-m".
- **Compare results only within one machine.** One evaluation run at a time, capped by a cgroup slice
  (`--cap-mb 24000`); nothing heavy beside a record run.
- Any other machine needs Linux with cgroup v2, `systemd-run --user`, python3 and elan. Record its specs in NOTES.md
  before a full run.
- `python3 Test/eval_driver.py run SPECS OUTDIR` runs an evaluation (one driver at a time, `eval/.driver.lock`); the same
  command resumes it. Exit code 3 (decoder bug or solver error), 4 (harness error) or a stage's stop code: stop and
  investigate.

## Lessons

- `ulimit -v` cannot cap memory: Lean's import reserves more than 4 GB of address space. Use the cgroup.
- Never `pkill -f` with a pattern that appears in your own shell command. Kill by PID.
- `/tmp` may be a tmpfs (RAM): large solver inputs go to disk.
- Bash reads a script while it runs: never edit `Test/run_all.sh`, or rebuild what it runs, while it is running.
- No module of `SolveBySat/` may run the solver at elaboration (the per-module libraries lack `spawn.c`).
- In Lean 4.36 `try … catch` in `MetaM` does not catch heartbeat or recursion-depth exceptions; use `tryCatchRuntimeEx`.
  `getConstInfo` waits for a theorem's proof and cannot be cancelled; use `getConstVal`.
- CaDiCaL 2.1.2 at its `-t` limit prints `c UNKNOWN` and exits 0.
- The elaborator runs tactics with `foApprox` and `ctxApprox` on; a bare `MetaM` has them off. Code that must behave as
  the tactic does sets its configuration itself.
