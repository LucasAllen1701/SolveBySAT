# SolveBySAT: notes for Claude Code

A Lean 4 tactic, `solve_by_sat`, that searches for small backward-chaining proofs by
reduction to SAT. The spec is `SPEC.md`; the Python prototype in `reference/` is the
authority for SPEC §5 and §6.1–6.8 where they disagree. `NOTES.md` records every
deviation from the spec and every decision, milestone by milestone. Read its Milestone 7
and Milestone 8 sections before touching the evaluation; `EVAL_PLAN.md` and `M8_PLAN.md` are
those milestones' plans (both closed). `M9_PLAN.md` is milestone 9's (closed by 6.15), and `M9_DESIGN.md` (at the
root, identical to the claude.ai project's copy; never edit it here) is the design it followed. **`M10_PLAN.md` is
milestone 10's (the last)**: at the root, identical to the claude.ai project's copy (md5 `24314ed2…`, amendment 7.10); never edit it here. **`TESTING.md`** (at the
root) is 10d's: the owner's findings, which Claude sorts and fixes in 10d-fix.

## Standing rules (from the project owner)

- Work in the milestones of SPEC §9 and the stages of `EVAL_PLAN.md` §9. For each one:
  state the plan in a few lines, implement it, run its acceptance tests and those of all
  earlier milestones, show the output, then **stop and wait** for the owner.
- Lean core and Std only (no Mathlib). Keep the module layout of SPEC §3.
- Do not widen the scope of SPEC §2. If a test needs something outside it, say so
  instead of adding it.
- Check every Lean API name and signature against the installed toolchain (4.36.0), and
  say where the spec or plan was wrong.
- If the decoder fails on a satisfiable CNF, it is a bug in the compiler or encoder: find
  it, do not work around it.
- Never weaken or delete a test to make it pass.
- **Tests set their options explicitly** (M9_PLAN 6.14): no test, script or harness path relies on a tactic default.
  A Lean test file starts with `import Test.Pin` and a `pin_option solve_by_sat.X v` line for every milestone 9
  option (it sets the option unless `-D` or an earlier `set_option` did, so the Lean suites' `-D` still switch it); an
  executable or the harness passes `SolveBySat.Pin.m9Off` (or `{ m9Off with … }`) to `compile`, never `{}` or the
  default argument. A new option gets a pin in every file. Only `Test/M9Defaults.lean` tests the defaults themselves.
- Record every deviation in `NOTES.md`; end each milestone's notes with a "Regression"
  line.
- Commit or push only when asked.
- **System settings** (such as `vm.overcommit_memory`) are changed only by the owner, or with his leave recorded in
  `NOTES.md` (M10_PLAN 7.8, follow-up 3).

### Milestone 7 (evaluation) rules

- The harness must not change what the encoder or decoder accept. The only encoder
  addition allowed is the optional `countOnly` mode of EVAL_PLAN §4.1, with its test.
- Filters, seeds, sample sizes and limits are pre-registered in `NOTES.md` (and
  `EVAL_PLAN.md` §10). Do not change them after seeing results; if one must change,
  record why and rerun everything it affects. After the pilot, only sample sizes may
  change, and only with the owner's approval.
- A decoder failure, or a monotonicity violation in §4.2 that is not a resource limit,
  stops the run: it is a bug to find, not a data point.

## Build and test

```sh
lake build                         # library
Test/run_all.sh                    # milestones 0 to 10 acceptance, its Lean tests compiled (about 1.5 h on the milestone 10 machine)
setsid nohup Test/m10_runall.sh eval/m10/LOG > /dev/null 2>&1 &   # run_all detached, LOG ends with its exit status
python3 Test/m10_logcmp.py OLD.log NEW.log   # two run_all logs, times and source positions normalized
Test/refinements.sh                # each SPEC 6.10 refinement alone (long)
lake build eval_corpus eval_run    # milestone 7 executables
lake build Test.EvalNamed          # loaded at run time by the named harness
lake build eval_numerals           # 7d-1 annotations, forest dumps, invariant check
lake build eval_scaling eval_pool test_countonly SynthLib   # 7c
lake build eval_run Test.M8Probe     # 8a: probe harness and hand examples
lake build test_m8diag m8b_dimacs73  # 8b: diagnostics test and SPEC 7.3 DIMACS writer
Test/m8c1_offswitch.sh              # 8c-1: flags off give 8b's DIMACS (in run_all.sh)
Test/m8c1_lean.sh                   # 8c-1: the Lean suite with the flags off, R1, R1 and R2 (in run_all.sh)
python3 Test/m8d_run.py status eval/m8d/runs full   # 8d: eval/m8d/STATUS.md (needs m8-data's data)
Test/m9a1_lean.sh                   # 9a-1: the Lean suite with iffEq off and on (in run_all.sh)
python3 Test/m9a1_check.py ../m8-data   # 9a-1: the 8a checks → eval/m9a1/CHECKS.md (needs an m8-data worktree)
lake build test_m9diff && .lake/build/bin/test_m9diff 600 4   # 9a-2: differentials with rules (in run_all.sh)
M9A2_KEEP=1 Test/m9a2_lean.sh; python3 Test/m9a2_classify.py LOGDIR   # 9a-2: the Lean suite with rewrite off/on/liberal (in run_all.sh)
python3 Test/m9a2_setup.py ../m8-data   # 9a-2: inputs of the 11 proofs and the 400 points (eval/m9a2/)
.lake/build/bin/eval_run rules9a eval/m9a2/specs_11.jsonl OUT   # 9a-2: the rules made per spec (strict and liberal)
setsid nohup Test/m9a2_full.sh > eval/m9a2/full_driver.log 2>&1 &   # 9a-2: the measurement (about 10 h)
python3 eval/m9a2/report.py              # 9a-2: eval/m9a2/RULES.md
python3 Test/m9a3_setup.py               # 9a-3: sample, specs, expectations (from eval/m9a3/inputs/)
python3 Test/m9a3_run.py runs|sizes pilot|full; … rules|project|status   # 9a-3: the steps of the run
setsid nohup Test/m9a3_full.sh > eval/m9a3/full_driver.log 2>&1 &   # 9a-3: the full run (about 3 h)
Test/m9a3_stopcheck.sh                    # 9a-3: the stop rules (in run_all.sh)
python3 eval/m9a3/report.py              # 9a-3: eval/m9a3/EVAL9A.md
Test/m9a4_offswitch.sh                    # 9a-4: rewrite on, rewriteTrim off gives 9a-3's DIMACS (in run_all.sh)
Test/m9a4_lean.sh                         # 9a-4: the Lean suite with rewriteTrim off and on (in run_all.sh)
Test/m9a4_stopcheck.sh                    # 9a-4: the stop rule, exit 11 (in run_all.sh)
python3 Test/m9a4_run.py sizes|check|runs pilot|full|project   # 9a-4: measurement, decision rule, rerun
setsid nohup Test/m9a4_full.sh > eval/m9a4/full_driver.log 2>&1 &   # 9a-4: the rerun (about 2.5 h)
python3 Test/m9a4_tests.py eval/m9a4/run_all_end.log; python3 eval/m9a4/report.py   # 9a-4: eval/m9a4/TRIM.md
Test/m9b_offswitch.sh                     # 9b: cases off gives 9a-4's DIMACS with rewrite on (in run_all.sh)
lake build test_m9bdiff && .lake/build/bin/test_m9bdiff 600 4   # 9b: differentials, fix 1, mutations (in run_all.sh)
Test/m9b_lean.sh                          # 9b: the Lean suite with cases off and on (in run_all.sh)
Test/m9b_stopcheck.sh                     # 9b: the stop rules, exit 12 (in run_all.sh)
python3 Test/m9b_setup.py inputs ../m7-data; python3 Test/m9b_setup.py specs   # 9b: group F, the specs, expect.jsonl
python3 Test/m9b_run.py runs|sizes pilot|full; … project|status   # 9b: the steps of the run
setsid nohup Test/m9b_full.sh > eval/m9b/full_driver.log 2>&1 &   # 9b: the full run
python3 eval/m9b/report.py                # 9b: eval/m9b/EVAL9B.md
python3 Test/eval_driver.py m9bm-selftest  # 9b-m: the driver's 9b-m stop rules, exit 13 (in run_all.sh)
python3 Test/m9bm_run.py setup; … runs|sizes calib|pilot|full; … project|check|status   # 9b-m: the steps
setsid nohup Test/m9bm_start.sh > eval/m9bm/start_driver.log 2>&1 &   # 9b-m: start record, calibration, pilot
setsid nohup Test/m9bm_full.sh > eval/m9bm/full_driver.log 2>&1 &     # 9b-m: the full runs and sizes
setsid nohup Test/m9bm_end.sh > /dev/null 2>&1 &   # end record eval/m9bm/run_all_end.log, with run_all's exit status
python3 eval/m9bm/report.py               # 9b-m: eval/m9bm/MEASURE.md
python3 Test/m9a5_sweep.py run|compare …  # 9a-5: the sweep before and after the fix → eval/m9a5/sweep/SWEEP.md
lake build test_m9a5diff && .lake/build/bin/test_m9a5diff 600 4   # 9a-5: hand forests, mutations, differentials (in run_all.sh)
Test/m9a5_offswitch.sh                    # 9a-5: rewriteMiddle off gives the DIMACS before 9a-5 (in run_all.sh)
lake env lean Test/M9a5Lean.lean          # 9a-5: two of the five goals with rewriteMiddle, kernel-checked (in run_all.sh)
python3 Test/eval_driver.py m9a5-selftest  # 9a-5: the driver's stop rules, exit 14 (in run_all.sh)
python3 Test/m9a5_run.py keys|invariant|qualify|choose; … runs pilot|full; … project|check|status   # 9a-5: the steps
setsid nohup Test/m9a5_sizes.sh > eval/m9a5/sizes_driver.log 2>&1 &   # 9a-5: sizes at N = 5 per version (about 4 h)
setsid nohup Test/m9a5_full.sh > eval/m9a5/full_driver.log 2>&1 &     # 9a-5: the 880 runs (about 7 h)
setsid nohup Test/m9a5_end.sh > /dev/null 2>&1 &   # end record eval/m9a5/run_all_end.log, with run_all's exit status
python3 eval/m9a5/report.py               # 9a-5: eval/m9a5/SELECT.md
Test/m9c_offswitch.sh                     # 9c: induction off gives the DIMACS before 9c (in run_all.sh)
lake build test_m9cdiff && .lake/build/bin/test_m9cdiff 600 4   # 9c: differentials with induction, mutations (in run_all.sh)
lake env lean Test/M9cLean.lean           # 9c: the 6.8 tests at their least N, kernel-checked (in run_all.sh)
Test/m9c_lean.sh                          # 9c: the Lean suite with induction off and on (in run_all.sh)
python3 Test/eval_driver.py m9c-selftest  # 9c: the driver's stop rules, exit 16 (in run_all.sh)
python3 Test/m9c_setup.py inputs ../m7-data; python3 Test/m9c_setup.py specs   # 9c: group F2, the specs, expect_*.jsonl
python3 Test/m9c_run.py runs pilot|full; … sizes|project|check|status   # 9c: the steps of the run
setsid nohup Test/m9c_full.sh > eval/m9c/full_driver.log 2>&1 &   # 9c: the 779 runs and the sizes (about 9.5 h)
setsid nohup Test/m9c_end.sh > /dev/null 2>&1 &   # end record eval/m9c/run_all_end.log, with run_all's exit status
python3 eval/m9c/report.py                # 9c: eval/m9c/EVAL9C.md
Test/m9c2_offswitch.sh                    # 9c-2: inductionUsing empty, inductionProofFields off give 9c's DIMACS (in run_all.sh)
lake build test_m9c2diff && .lake/build/bin/test_m9c2diff 600 4   # 9c-2: differentials with listed principles and proof fields, mutations (in run_all.sh)
lake env lean Test/M9c2Lean.lean; lake env lean Test/M9c2Fix.lean   # 9c-2: the 6.10 tests, and 6.11's fix (in run_all.sh)
Test/m9c2_lean.sh                         # 9c-2: the Lean suite with the 9c-2 options off and on, 800000 heartbeats (in run_all.sh)
python3 Test/eval_driver.py m9c2-selftest # 9c-2: the driver's stop rules, exit 17, and every stop code's name (in run_all.sh)
.lake/build/bin/eval_run shapetest NAMES… # 9c-2: 6.10's shape test on principles
python3 Test/m9c2_setup.py specs; python3 Test/m9c2_run.py runs pilot|full; … sizes|project|check|status   # 9c-2: the steps
setsid nohup Test/m9c2_full.sh > eval/m9c2/full_driver.log 2>&1 &   # 9c-2: the 651 runs and the sizes (about 10 h)
setsid nohup Test/m9c2_end.sh > /dev/null 2>&1 &   # end record eval/m9c2/run_all_end.log, with run_all's exit status
python3 eval/m9c2/report.py               # 9c-2: eval/m9c2/EVAL9C2.md
Test/m9b2_offswitch.sh                    # 9b-2: byCases, byContra off give the DIMACS before 9b-2 (in run_all.sh)
lake build test_m9b2diff && .lake/build/bin/test_m9b2diff 600 4   # 9b-2: differentials with excluded middle and contradiction, mutations (in run_all.sh)
lake env lean Test/M9b2Lean.lean          # 9b-2: the 6.12 tests, axioms, tactic-level mutations (in run_all.sh)
Test/m9b2_lean.sh                         # 9b-2: the Lean suite with byCases, byContra off and on, 3200000 heartbeats (in run_all.sh)
python3 Test/eval_driver.py m9b2-selftest # 9b-2: the driver's stop rules, exit 18 (in run_all.sh)
lake env lean Test/M9b2Profile.lean       # 9b-2: the profile of m9b_nested (about 10 min)
python3 Test/m9b2_setup.py inputs ../m7-data; python3 Test/m9b2_setup.py specs   # 9b-2: group F3 (empty), the specs, expect_*.jsonl
python3 Test/m9b2_run.py runs pilot|full; … sizes|project|check|status   # 9b-2: the steps of the run
setsid nohup Test/m9b2_full.sh > eval/m9b2/full_driver.log 2>&1 &   # 9b-2: the 536 runs and the sizes (about 8 h)
setsid nohup Test/m9b2_end.sh > /dev/null 2>&1 &   # end record eval/m9b2/run_all_end.log, with run_all's exit status
python3 eval/m9b2/report.py               # 9b-2: eval/m9b2/EVAL9B2.md
lake env lean Test/M9Defaults.lean        # the defaults (M9_PLAN 6.14): one goal per default option, proof fields, instances, axioms (in run_all.sh)
Test/m9end_lean.sh                        # the defaults: the Lean suite, every option off against the defaults, 200000 heartbeats → eval/m9end/lean_suite/SUMMARY.txt (about 1 h)
lake env lean Test/M10Search.lean         # 10a: N search (also M10Feedback, M10Heartbeats, M10Bang, M10Classical, M10TryThis; in run_all.sh)
SOLVE_BY_SAT_SOLVER=Test/m10_slow_solver.py SOLVE_BY_SAT_SLOW_ABOVE=1000 lake env lean Test/M10Timeout.lean   # 10a: time limit (and M10Cancel; in run_all.sh)
python3 eval/m10/probe/lsp_probe.py FILE [--edit-after S] [--watch-solvers] [--serve]   # 10a step 4: what the language server shows (--serve: lake serve)
lake lean FILE                            # 10a-2: a file with the library compiled (lake env lean is interpreted unless --plugin=.lake/build/lib/libSolveBySat_SolveBySat.so)
eval/m10/precompile/compiled_pass.sh      # 10a-2: run_all's Lean test files compiled (with --plugin)
M10_MODE=compiled M10_MEASURE_OUT=F lake lean eval/m10/precompile/Measure.lean; python3 eval/m10/precompile/report.py   # 10a-2: MEASURE.md
lake build SolveBySat SolveBySat:shared  # 10b: the library and its shared library (lake build SolveBySat alone does not relink the .so)
python3 Test/readme_check.py; lake lean Test/Readme.lean   # 10b: README.md's Lean blocks, verbatim and in order, and their messages (in run_all.sh)
python3 Test/eval_driver.py m10-selftest  # 10c: the driver's stop rules of M10_PLAN 4.1, exit 19 (in run_all.sh)
python3 Test/m10c_run.py setup|refs; … runs check|pilot|full [--publish]; … project|check|status   # 10c: the steps (setup and refs read tags m7-data, m9-data)
setsid nohup python3 Test/m10c_run.py runs full --publish > eval/m10/full_driver.log 2>&1 &   # 10c: the final evaluation and the limits study (about 18 h)
python3 eval/m10/report.py                # 10c: eval/m10/FINAL.md
lake lean Test/M10dFix.lean; lake lean Test/M10Stop.lean   # 10d-fix: the list optional, -t, getConstVal; stops, phases, same CNF, mutations (in run_all.sh)
SOLVE_BY_SAT_SOLVER=Test/m10_unknown_solver.py lake lean Test/M10Unknown.lean   # 10d-fix: c UNKNOWN is the time limit (in run_all.sh)
python3 eval/m10/probe/lsp_probe.py FILE --serve --watch-solvers --steps JSON --sample-out CSV --diag-out JSONL   # 10d-fix: scripted edits, CPU and memory samples
python3 eval/m10/fix/probe_summary.py CSV…; python3 eval/m10/fix/display.py JSONL DECLS.json   # 10d-fix: what a probe run shows
M10_ENCODER=stop M10_MODE=X M10_MEASURE_OUT=F lake lean eval/m10/precompile/Measure.lean; python3 eval/m10/fix/measure_cmp.py BEFORE AFTER…   # 10d-fix: encoder speed
lake lean Test/M10Fix2.lean; SOLVE_BY_SAT_SOLVER=/nonexistent/cadical lake lean Test/M10Fix2Solver.lean   # 10d-fix-2: an error while solving (N, stage, summary), the pinned call without [] (in run_all.sh)
lake lean Test/M10Groups.lean; lake lean Test/M10Attr.lean; lake lean Test/M10Export.lean   # 10d-fix-2: grouped options, @[solve_by_sat], export and import, with their mutations (in run_all.sh)
python3 Test/m10fix2_changeover.py        # 10d-fix-2: the changeover of call options to set_option (done; report eval/m10/fix2/changeover_report.txt)
python3 eval/m10/fix2/repro.py LABEL [serve [FILE]]; python3 eval/m10/fix2/forktest.py   # 10d-fix-2: finding 3's reproduction under strace, fork's rule
python3 eval/m10/fix2/chains_run.py; python3 eval/m10/fix2/chains_report.py   # 10d-fix-2: chains of rewrites (W1 to W4, about 35 min) → eval/m10/fix2/CHAINS.md
lake lean Test/M10Spawn.lean             # 10d-fix-3: posix_spawn, the start record, spawnMutant, kill and reaping, both ways (in run_all.sh)
lake build m10_spawncheck && python3 eval/m10/fix3/spawncheck.py   # 10d-fix-3: finding 3's check (run under vm.overcommit_memory 0 and 1; C helper Test/c/m10_reserve.c)
lake lean Test/M10Native.lean; Test/m10_native.sh   # 10d-fix-4: the native-code check, a bare lake env lean and its mutation (in run_all.sh)
python3 eval/m10/long/make_goals.py [--sorry]   # 10d-fix-4: the long runs' goal files and manifest.jsonl
setsid nohup python3 eval/m10/long/run.py run > eval/m10/long/driver.log 2>&1 &   # 10d-fix-4: the long runs (about 47 h; run.py status)
python3 eval/m10/long/report.py          # 10d-fix-4: eval/m10/long/LONG.md
setsid nohup python3 Test/run_all_par.py eval/m10/LOG > /dev/null 2>&1 &   # 10e-1: run_all.sh's own sections, the independent ones in parallel (6 workers), the timing-sensitive ones alone; same LOG, and LOG.times (--list shows the parts)
lake lean Test/Encoder.lean; lake lean eval/m10/encoder/Example.lean   # 10e-1: ENCODER.md's section 12, and the data behind it (in run_all.sh: the first)
gh workflow run platforms.yml --ref m10 -f rev=COMMIT   # 10e-1: the platform check on GitHub (the file must also be on main)
```

Since 10b (M10_PLAN 7.2, decision 2) `run_all.sh` and the Lean suites' scripts run every Lean test file compiled, as
`lake env lean $SBS_PLUGIN FILE` with `SBS_PLUGIN=--plugin=.lake/build/lib/libSolveBySat_SolveBySat.so`; run a test file
by hand the same way, or with `lake lean FILE` (the `lake env lean FILE` lines above are interpreted, about 50 times
slower, and heartbeat limits written for compiled counts fail there).

## Layout and where the data lives

- `SolveBySat/` the tactic (SPEC §3). `Test/` the acceptance tests (M0–M9), the evaluation harness
  (`EvalCorpus`, `EvalRun`, `EvalNumerals`, `EvalPool`, `EvalScaling`, `M8Facts`, `M8Rules`, `M8Diag`, the
  Python drivers and the `m8*_run.py` / `m8*_full.sh` scripts, milestone 9's `m9*_setup.py`, `m9*_run.py`,
  `m9*_full.sh` and the diff executables `M9*Diff.lean`), the four benchmarks (`Test/MathBench.lean` to
  `MathBench4.lean`), `Test/Pin.lean` (the pins) and `Test/capped.sh`. `reference/` the Python prototype (extended
  for milestone 9's differentials).
- `SPEC.md` (milestones 7, 8 and 9 folded in), `NOTES.md`, `EVAL_PLAN.md` (milestone 7, closed by §10.11),
  `M8_PLAN.md` (milestone 8, closed by 4.7), `M9_PLAN.md` (milestone 9, closed by 6.15) and `M9_DESIGN.md`, `EVAL.md`
  (milestone 7's report).
- `eval/` on `main` holds only (`eval/README.md` has the list and why):
  - milestone 7's `report.py`, `merge.py`, `reviews/` and `README.md`;
  - in each of `eval/m8a/`, `m8b/`, `m8c1/`, `m8c2a/`, `m8d/`, its report (`PROBE.md`, `DIAG.md`, `SCALE.md`,
    `R3SIM.md`, `EVAL8.md`) and the `report.py` that writes it;
  - the test fixtures `eval/m8b/specs_named_dimacs.jsonl` and `eval/m8b/dimacs_md5.txt`, read by
    `Test/m8c1_offswitch.sh` (in `run_all.sh`);
  - `run_all_m8_merge.log`, the regression log of the milestone 8 merge;
  - in each of `eval/m9a2/` to `eval/m9b2/` and `eval/m9bm/`, its report (`RULES.md`, `EVAL9A.md`, `TRIM.md`,
    `EVAL9B.md`, `MEASURE.md`, `SELECT.md`, `EVAL9C.md`, `EVAL9C2.md`, `EVAL9B2.md`) and its `report.py`;
    `eval/m9a1/CHECKS.md` (written by `Test/m9a1_check.py`); in `eval/m9end/`, `lean_suite/SUMMARY.txt` and the
    two `run_all` logs;
  - milestone 9's test fixtures, read by the scripts of `run_all.sh`: `eval/m9a4/specs_offswitch.jsonl` and the
    `offswitch_md5.txt` of `m9a4`, `m9b`, `m9a5`, `m9c2`, `m9b2`; `eval/m9a3/specs.jsonl`, `eval/m9a3/expect.jsonl`,
    `eval/m9a4/expect.jsonl`, `eval/m9b/specs_R.jsonl`, `eval/m9b/expect.jsonl` (the stop checks); the benchmark
    manifests `eval/m9b/bench.jsonl`, `eval/m9c/bench2.jsonl`, `eval/m9c2/bench3.jsonl`, `eval/m9b2/bench4.jsonl`;
  - `run_all_m9_merge.log`, the regression log of the milestone 9 merge.
- **All milestone 7 data is on the annotated tag `m7-data`** (the head of branch `eval-m7`), **all
  milestone 8 data on `m8-data`** (the head of branch `m8`) and **all milestone 9 data on `m9-data`** (the head of
  branch `m9`). The three branches are archives: never commit to them. NOTES.md, "End of milestone 7", "End of
  milestone 8" and "End of milestone 9", list the removed paths. The reports regenerate on their tag only, e.g.
  `git worktree add ../m9-data m9-data && cd ../m9-data && python3 eval/m9b2/report.py` (`eval/README.md` has every
  command). Without the data, each milestone 8 and 9 `report.py` prints that the data is on its tag and exits 1,
  writing nothing. The milestone 9 commands of "Build and test" that set up, run or report an evaluation
  (`m9*_setup.py`, `m9*_run.py`, `m9*_full.sh`, `m9*_end.sh`, `report.py`) need the data: run them on `m9-data`.

## Setting up a test machine for a capped evaluation run

**The milestone 10 machine** (M10_PLAN 1, "The machine"; NOTES.md, "10a: the features", the machine): a third
computer used only for computation, an Intel Core i5-10400 (6 cores, 12 threads, 2.9 to 4.3 GHz), 31 GiB of memory with
**no swap**, a 233 GB disk (about 45 GB free at the start of 10a), Arch Linux (kernel 7.3.6). elan in `~/.elan` with
Lean 4.36.0 and its CaDiCaL 2.1.2 (a system `cadical` 3.1.0 is on `PATH` but is not used: `findSolver` takes the
toolchain's), `vm.overcommit_memory = 1` in `/etc/sysctl.d/99-overcommit.conf`, the memory controller delegated to the
user session, git's identity and push access set in the repository. Its rules:

- **The memory cap is 24 GB per run** (one slice, `--cap-mb 24000`), with `MemorySwapMax=0` kept in the driver's slices
  although the machine has no swap. That leaves about 7 GiB for the system and the programs beside it.
- **One run at a time** in evaluations, so that solve times are comparable. (`run_all.sh` is not an evaluation, but run
  nothing heavy beside a record run.)
- **No DIMACS dumps or other large scratch files**: counts are recorded instead. The tactic's solver input is a
  temporary file, removed after each solve.
- **Results are compared only within one machine**: every comparison in 10c runs its own baseline here.

Requirements (any machine):
- Linux with cgroup v2. A systemd user session must have the memory controller delegated:
  `cat /sys/fs/cgroup/user.slice/user-$(id -u).slice/user@$(id -u).service/cgroup.controllers`
  must list `memory`.
- `systemd-run --user` and `systemctl --user`, python3, elan. `lean-toolchain` pins
  4.36.0, and its bundled `cadical` (2.1.2) is used.
- Set `vm.overcommit_memory = 1` (NOTES.md, "7b: full run on the test machine"): in heuristic mode, forks of `lake` and
  of the shard are refused with ENOMEM.
- The milestone 7 machine checks (corpus determinism, the 36 named cases, `eval/test_runs/`'s resume and
  OOM scripts) need the archived data: run them in an `m7-data` worktree. The corpus md5 sums (header line
  excluded): `corpus_A.jsonl` `82c42f9261ad…`, `corpus_B.jsonl` `e74e5dd25bd8…`; `corpus_stats.txt`
  `a332af976598…`. The named cases must equal `eval/fix_check3/named` there in outcome, N and skeleton.
- The run-time modules `Test.MathBench` and `Test.EvalNamed` must be built (`lake build Test.MathBench Test.EvalNamed`)
  before `eval_run` runs group B or the named cases.

Machine differences (CPU speed, RAM) change times and possibly which goals hit the cap. Record the
machine's specs in NOTES.md before a full run.

**Earlier machines** (compared with this one only through a same-machine baseline): up to 9b, an Intel Core i7-10510U
laptop, 7.5 GiB, NVMe, cap 2.5 GB (NOTES.md, "7b: full run on the test machine"); from 9b-m to the end of milestone 9, an
Intel Core i7-3930K, 15 GiB (31 GiB from 6 December 2026), 2 GiB of swap, a rotating disk, cap 10 GB (M9_PLAN 6.6, 6.7;
NOTES.md, "9b-m", "The test machine's memory upgrade").

## Status (24 December 2026, 10e-1)

- **Milestone 7 (evaluation) is done** and merged into `main` (NOTES.md, "Milestone 7: summary" and "End
  of milestone 7: spec, archive tag and merge"; EVAL_PLAN §10.11). Bugs it found and fixed: two decoder bugs
  (R1, R2 in `Test/M7Lean.lean`) and the type-template fix (EVAL_PLAN §10.7). `countOnly`
  (`EncodeOptions.countOnly`, tested by `test_countonly`) was its only encoder addition.
- **Milestone 8 (scale, `M8_PLAN.md`) is done** and merged into `main` (NOTES.md, "Milestone 8" and "End of
  milestone 8: spec, archive tag and merge"; M8_PLAN 4.7). Stages: 8a the rewriting probe (`PROBE.md`), 8b the
  measurements (`DIAG.md`), 8c-1 R1 and R2 (`SCALE.md`), 8c-2a the R3 simulation (`R3SIM.md`), 8d the evaluation
  (`EVAL8.md`). The encoding stays one-shot (4.2); only exact reductions were accepted (4.4).
  - **R1 and R2 are on by default** in the tactic: R1 node bounds (`EncodeOptions.nodeBounds`, option
    `solve_by_sat.nodeBounds`: node–clause bounds with the scope term e(c), and the early exit when s(root) > N),
    R2 exclusive pairs (`exclusivePairs`, `solve_by_sat.exclusivePairs`). `solve_by_sat.refinements := false`
    switches them off too. Dead `cl`/`gp` literals become constant false through `CNF.kill` (unit clause in family
    "11 node bounds"). Mutation-only options `boundsScope`, `boundsTight`, `exclusiveMutant`; testing-only tactic
    option `solve_by_sat.checkBounds` (the model check).
  - Not built: R3 (simulated, projected ratio 0.9925 > 0.8, 4.6), R4 (set aside), R5 (dropped) (4.5).
- **Milestone 9 (`M9_PLAN.md`) is done** and merged into `main` (NOTES.md, the sections "9a-1" to "End of milestone 9:
  the defaults", and "End of milestone 9: spec, archive tag and merge"; M9_PLAN 6.15; made on branch `m9` from `main` at `c3086d1`, its data on
  tag `m9-data`): rewriting first (9a), then cases
  and induction (9b–9d, planned after 9a-3). The design is `M9_DESIGN.md` (at the root since 9a-3, identical to the claude.ai project's). **The defaults are M9_PLAN 6.14's**
  (decision 2, since the defaults stage): `iffEq`, `rewrite` (strict selection, with `eqTrans` and `rewriteTrim`) and
  `cases` **on**; `rewriteMiddle`, `rewriteLiberal`, `induction`, `byCases`, `byContra` off; `inductionUsing` empty;
  `inductionProofFields` follows `induction` unless set (`CompileOptions.inductionProofFields : Option Bool`, read
  through `CompileOptions.proofFields`). The defaults are constructive (`propext` at most); `byCases` and `byContra`
  make proofs classical. Decision 3: an instance binder (`isClass?`) is never an `induction` candidate. Until 6.14
  every milestone 9 option was off by default (owner decision 4) except `rewriteTrim`; the tests are pinned to that
  (`Test/Pin.lean`).
  - **9a-1 is done** (NOTES.md, "9a-1: ↔ as equations"): `CompileOptions.iffEq`, option `solve_by_sat.iffEq` or
    `(iffEq := true)` in the call (after `(nodes := N)`): every `↔` head on any split path also gives the paths
    `L = R` (recipe `propext`, suffix `.propext`) and `R = L` (`Eq.symm`, `.propext_symm`); a path that cannot be
    compiled is dropped with a note. `verbose` prints the paths added when there are any. Testing-only option
    `solve_by_sat.iffEqMutant` (the recipes swapped). Tests: `Test/M9Lean.lean`, `Test/m9a1_lean.sh` (the Lean
    suite with `iffEq` off and on), both in `run_all.sh`. The 8a checks: `Test/m9a1_setup.py`, `eval_run iffeq-count`,
    `Test/m9a1_check.py` → `eval/m9a1/CHECKS.md`.
  - **9a-2 is done** (NOTES.md, "9a-2: equality rules made per use"; `eval/m9a2/RULES.md`): `CompileOptions.rewrite`
    (option `solve_by_sat.rewrite`, or `(rewrite := true)` after `(iffEq := b)`), `eqTrans` (default true;
    `(eqTrans := false)`), `rewriteSymbols` (option, comma list; `(rewriteSymbols := [c, …])`). The pure selection and
    clause shapes are `SolveBySat.Rules` (end of `Forest.lean`), shared with `Test/M9Diff.lean`; the compiler's
    `addRules` builds each rule's statement and proof, runs the static motive check, compiles the statement as a
    clause (global, or local to the root) and checks its shape against `Rules.mkRule`/`mkCore` (an internal error if
    not). Origin `.rule k`, `Compiled.rules`, `Compiled.ruleStats`. Decoder: the stored proof, `synMatch` before
    `isDefEq` for rule nodes, and a check that the proof proves the clause. Testing-only options
    `rewriteIneligibleMutant`, `rewriteContextMutant`, `rewriteLiberal`. With `rewrite` off nothing changes (54/54).
  - **9a-3 is done** (NOTES.md, "9a-3: evaluation"; `eval/m9a3/EVAL9A.md`): M9_PLAN 4 with amendment 6.2, 400 runs
    (group 1 8a's 200 specs, groups 2 and 3 the sample of `eval/m9a3/sample.tsv`) with
    `nodeBounds,exclusivePairs,iffEq,rewrite`; no stop. The driver's 9a-3 stop rules (exit 10) are on when
    `SOLVE_BY_SAT_EVAL_M9A3=eval/m9a3/expect.jsonl` is set; their test `Test/m9a3_stopcheck.sh` is in `run_all.sh`.
  - **9a-4 is done** (NOTES.md, "9a-4: trimming that keeps every proof"; `eval/m9a4/TRIM.md`): M9_PLAN 6.3.
    `CompileOptions.rewriteTrim` (option `solve_by_sat.rewriteTrim`) is **on by default**, but it acts only with
    `rewrite`, which stays off. A generated rule that a kept clause duplicates or covers is left out (`Rules.trim`,
    `Forest.dropClauses`, the compiler's `applyTrim`), and every proof stays at the same N (the argument is in NOTES).
    `verbose` lists the rules left out. `rewriteLiberal` is now a user option, off by default. The harness default
    for `rewriteTrim` is off (`rewriteTrim` in `SOLVE_BY_SAT_EVAL_FLAGS`); 9a-3's settings pin it off. 9a-2's exact
    rule lists in `Test/M9Lean.lean` and `Test/m9a2_lean.sh` pin it off, with twins that have it on. The 9a-3 rerun with
    trimming: 400 runs, no proof lost, one gained. Testing-only option `solve_by_sat.outcomeLog`; driver stop rule
    with `SOLVE_BY_SAT_EVAL_M9A4=eval/m9a4/expect.jsonl` (exit 11).
  - **9b is done** (NOTES.md, "9b: family 1"; `eval/m9b/EVAL9B.md`): M9_PLAN 5 with amendments 6.4 and 6.5.
    `CompileOptions.cases` (option `solve_by_sat.cases`, or `(cases := true)` in the call, after the other options), off by
    default: elimination clauses for `∨`, `∃` and `False` heads (and `False.elim`), case positions whose children resume
    their parent's goal (families 12 and 13, literals zc, r, rs), decoded as `Or.elim`, `Exists.elim`, `False.elim`.
    With `cases` off the CNF is unchanged (54/54, 20/20). Testing-only option `solve_by_sat.casesMutant`. Driver stop
    rules with `SOLVE_BY_SAT_EVAL_M9B=eval/m9b/expect.jsonl` (exit 12). Benchmark `Test/MathBench.lean`: 7 proved with
    every option off, 24 with `cases`, 30 with `cases`, `iffEq` and `rewrite`; group R no proof lost, 4 gained.
  - **9b-m is done** (NOTES.md, "9b-m: the new machine, memory reruns and the liberal variant" and "9b-m: a loose bound
    variable in the liberal selection"; `eval/m9bm/MEASURE.md`): M9_PLAN 6.6, measurement only, on the new machine.
    Calibration at 2.5 GB agreed with 9b (0 disagreements); the 117 oom crashes rerun at 10 GB (3 proved, 6 still oom);
    the liberal variant (`rewriteLiberal` in `SOLVE_BY_SAT_EVAL_FLAGS`, settings `rwtrimlib`, `rwtrimcaseslib`) on
    groups B and R, its sizes on R and F, and the five named goals. Driver stop rules with
    `SOLVE_BY_SAT_EVAL_M9BM=<expect.jsonl>` (exit 13; modes calib, mem, lib); the driver writes the slice's `memory.peak` per shard to
    `OUTDIR/peaks.jsonl`. One known bug, recorded and not fixed: the liberal selection can leave a bound variable
    loose (one internal error in the liberal sizes).
  - **9b-m is accepted** (M9_PLAN 6.7). The cap is 10 GB for every evaluation on the new machine (6.7, decision 2).
  - **9a-5 is done** (NOTES.md, "9a-5: selection breadth"; `eval/m9a5/SELECT.md`): M9_PLAN 6.7.
    - The fix: the liberal variant makes no rule whose context has a loose bound variable. The sweep found 0
      differences, and the one spec that failed now compiles.
    - The middle variant: `CompileOptions.rewriteMiddle` (option `solve_by_sat.rewriteMiddle`, or
      `(rewriteMiddle := true)` after `(rewriteLiberal := b)`), off by default. It uses `Rules.Middle.chosen`, which is
      `typed`: the narrowest version for which the 5 liberal-only goals qualified. With `rewriteLiberal` also on, the
      liberal variant is used.
    - Testing-only options: `rewriteMiddleVersion` (`typed`/`untyped`/`reach`), `rewriteMiddleMutant`,
      `rewriteLiberalFixMutant`.
    - Harness: `rewriteMiddle`, `middleTyped`, `middleUntyped` and `middleReach` in `SOLVE_BY_SAT_EVAL_FLAGS`, and the
      driver stop rules with `SOLVE_BY_SAT_EVAL_M9A5=<expect.jsonl>` (exit 14).
    - The invariant strict ⊆ typed ⊆ untyped ⊆ reach ⊆ liberal holds (980 records).
    - Runs at 10 GB: strict B 29 and R 196 (the same-machine baseline for 9b-2 and 9c, in `eval/m9a5/runs/strict_*`);
      `typed` B 30 and R 194. All 5 goals are proved at the liberal N, and 0 stops.
  - **9c is done** (NOTES.md, "9c: family 2"; `eval/m9c/EVAL9C.md`): M9_PLAN 6.8 with amendment 6.9.
    - `CompileOptions.induction` (option `solve_by_sat.induction`, or `(induction := true)` last in the call), off by
      default. Every binder of a goal position whose type passes 6.9's candidate test gets one rule: structural
      induction if the type has a recursive field, case analysis if not. The rule uses Lean's own default eliminators
      (`Nat.recAux`, `Nat.casesAuxOn`, else `T.rec` / `T.casesOn`).
    - The encoding: case children re-enter the goal with the binder's slot substituted (literal sb), and the induction
      hypotheses are local clauses of the case (origin `.indHyp`). This is family 14, with weak node bounds.
    - Testing-only options: `solve_by_sat.inductionRaw` (the raw `T.rec`) and `inductionMutant`
      (`link`/`ih`/`fresh`/`subst`).
    - Harness: `induction` and `inductionRaw` in `SOLVE_BY_SAT_EVAL_FLAGS`; the driver's stop rules with
      `SOLVE_BY_SAT_EVAL_M9C=<expect.jsonl>` (exit 16); run kind "bench2" (`Test/MathBench2.lean`, resolved in its
      namespace).
    - Results: B2 proved 0 with every option off, 32 with `induction`, 37 with it and `iffEq`, `rewrite`, `cases`.
      F2 proved 0. B 27 and R 191 against 9a-5's 29 and 196, all lost to timeouts.
  - **9c-2 is done** (NOTES.md, "9c-2"; `eval/m9c2/EVAL9C2.md`): M9_PLAN 6.10 with amendment 6.11.
    - `CompileOptions.inductionUsing` (option `solve_by_sat.inductionUsing`, or `(inductionUsing := [p₁, …])`) lists
      principles: each that passes 6.10's shape test gives one rule per candidate binder of its motive's type, unless a
      rule already made covers it. `inductionProofFields` (option, or `(inductionProofFields := true)`) admits types with
      proof fields, each field a case hypothesis (origin `.minorHyp`). Both off by default.
    - 6.11's fix: case hypotheses (proof fields, listed premises) and listed induction hypotheses are preprocessed
      (SPEC 4.1); a binder whose type is a class gets no proof-field case analysis. Testing-only
      `solve_by_sat.inductionUsingMutant` (`ihPrem`/`dropField`/`wrongField`/`params`/`noPreprocess`).
    - Harness: `inductionUsing`, `inductionProofFields` in `SOLVE_BY_SAT_EVAL_FLAGS`, a spec's `using`, run kind
      "bench3" (`Test/MathBench3.lean`), settings `rwtrimcasesindpf`, driver stop rules with
      `SOLVE_BY_SAT_EVAL_M9C2=<expect.jsonl>` (exit 17). The Lean suite's comparison runs at 800000 heartbeats (owner's
      decision: M8Probe's P2 exceeds 200000).
    - Results: B3 0, 22 and 24 of 24; F2 0 of 139; B2 37 and R 190 against 9c's 37 and 191 (one timeout at the same N).
      The first evaluation stopped on 6.11's bug; its data is at `b8e0506`.
  - **9b-2 is done** (NOTES.md, "9b-2"; `eval/m9b2/EVAL9B2.md`): M9_PLAN 6.12 with amendment 6.13.
    - `CompileOptions.byCases` (option `solve_by_sat.byCases`, or `(byCases := true)` last in the call) and `byContra`
      (`solve_by_sat.byContra`, `(byContra := true)`), off by default; **both make proofs classical**
      (`Classical.choice`). `byCases`: an excluded-middle clause `p ∨ ¬p` (`Classical.em`) with its `Or.elim` for each
      candidate (targets of proposition positions and clause heads, not True/False, every variable owned), in the
      innermost scope whose variables it uses (global, a goal position, or a case position: fix A). `byContra`: every
      proposition position g gets a built-in contradiction rule whose premise F_g (target False) has the hypothesis
      `¬tgt(g)`, whose premise resumes g (fix B: literal rp, family 15; 9c's sb carried along the edge). Decoded as
      `Classical.byContradiction` and `Classical.em`; a candidate's level variables get fresh level metavariables.
    - Testing-only `solve_by_sat.byContraMutant` (`em`/`link`/`scope`/`sb`).
    - Harness: `byCases`, `byContra` in `SOLVE_BY_SAT_EVAL_FLAGS`, run kind `bench4` (`Test/MathBench4.lean`), setting
      `rwtrimcasesbcc`, records `em_candidates`, `em_scopes`, `em_left_out`, `contra_rules`, `em_used`, `contra_used`,
      `not_tgt_used`; driver stop rules with `SOLVE_BY_SAT_EVAL_M9B2=<expect.jsonl>` (exit 18). The Lean suite's
      comparison runs at 3200000 heartbeats (owner's decision: M9Lean's `m9b_nested` needs more than 1600000 with both
      options; its profile is in NOTES and EVAL9B2.md).
    - Group F3 is empty (0 per tier: every goal with a classical constant also has an out-of-reach obstacle, mostly
      `of_decide_eq_true`); owner's decision: no substitute. Results: B4 0, 15, 19, 21 of 24; B 21 and R 187 against
      9a-5's 29 and 196 (all losses timeouts; R gains 1); R's CNFs ×3.47 at N = 5.
  - **The defaults stage is done** (NOTES.md, "End of milestone 9: the defaults"; M9_PLAN 6.14): every test pinned
    (checked by `run_all` before the change, `eval/m9end/run_all_pinned.log`), the defaults, `Test/M9Defaults.lean`,
    the measurement (`eval/m9end/lean_suite/SUMMARY.txt`: 306 calls, 0 lost, 4 gained, 2 lower, 0 higher), the end
    record `eval/m9end/run_all_end.log` (exit status 0). Testing only: `SOLVE_BY_SAT_NO_PINS=1` makes `pin_option`
    do nothing; `outcomeLog` also logs `# heartbeats K` per call.
  - **The end of milestone 9** (M9_PLAN 6.15): SPEC.md revised in the claude.ai project (md5 `daa6db0f…`) and
    committed on `m9`, the tag `m9-data`, the merge into `main` (`eval/run_all_m9_merge.log`).
- **Milestone 10 (`M10_PLAN.md`), the last, is in progress** on branch `m10` (from `main` at `52b457d`). 9d and the
  lazy option are out of scope (`LATER.md` in the claude.ai project).
  - **10a, the features, is done** (NOTES.md, "10a: the features"; M10_PLAN 2), waiting for the owner. Every call that
    relied on the default N = 8 is pinned to `(nodes := 8)` (pin check `eval/m10/run_all_pinned.log`: the same results
    as the merge log). Without `(nodes := N)` the tactic searches N = max(s(root), 1) to `maxNodes`. New options, each in
    the docstring with its default: `solve_by_sat.maxNodes` / `(maxNodes := k)` (10), `timeout` / `(timeout := s)` (60 s,
    provisional; 0 none), `classical` / `(classical := true)` (off; turns `byCases` and `byContra` on), `feedback` (on:
    a line per N in the editor's snapshot or on stderr, and the summary), `suggest` (on: "Try this" with the pinned
    call and `exact …`). `solve_by_sat!` tries a second phase with `rewriteMiddle`, `induction` and its proof fields.
    Cancellation through the command's token kills the solver (`runSolverWith` in `Solver.lean`). The heartbeat limit
    gives a message naming the stage; with `(nodes := N)` it is checked as in milestone 9 (not after the encoding).
    Tests `Test/M10*.lean` (in `run_all.sh`; M10Timeout and M10Cancel with `Test/m10_slow_solver.py`); old test files pin
    the new options (`maxNodes` 10, `timeout` 0, `classical`, `feedback`, `suggest` false). End record
    `eval/m10/run_all_10a.log` (exit status 0).
  - **10a-2, precompiling, is done** (NOTES.md, "10a-2: precompiling"; M10_PLAN 7.1), waiting for the owner.
    `precompileModules = true` for `SolveBySat` (`lakefile.toml`, `lakefile.lean` since 10d-fix-3); CNFs unchanged (off-switch scripts byte-identical,
    96 DIMACS texts the same both ways). **The tactic runs compiled** in the editor (`lake serve`, `lean --server`),
    `lake build` and `lake lean`, also downstream (`require` by path and by git); **`lake env lean` stays interpreted**
    unless given `--plugin=.lake/build/lib/libSolveBySat_SolveBySat.so`, so `run_all`'s Lean tests run interpreted.
    Compiled encodes about 49× faster with about 37× fewer heartbeats (`eval/m10/precompile/MEASURE.md`); the 54
    re-elaboration goals all finish under the defaults both ways. Open for the owner: (1) the trichotomy goal still runs
    out of the default `maxHeartbeats` at N = 7 compiled (proposal: with `timeout > 0`, do not add the encoding's
    heartbeats to the call); (2) proposal to run `run_all`'s Lean tests compiled (`M10Heartbeats`' limits are
    interpreted counts and fail compiled). `Test/M10Cancel.lean`'s encoding case is now N = 6 with the token at 0.1 s.
    Both proposals were accepted as M10_PLAN amendment 7.2.
  - **10b, the user guide, is done** (NOTES.md, "10b: the user guide"; M10_PLAN 3 and 7.2), waiting for the owner.
    7.2's two changes: with `timeout > 0` the encoding's heartbeats are not added to the call (with `timeout = 0` they
    are), so the trichotomy goal is proved at N = 7 under every default; `run_all` runs its Lean tests compiled (87 min
    against 211), `M10Heartbeats` in compiled counts with every stage's message, the suites' heartbeat settings kept.
    **`README.md`** is the user's guide (SPEC.md stays the design); `Test/Readme.lean` compiles its every Lean block
    (the marked ones guarded by the messages it shows) and `Test/readme_check.py` checks they appear verbatim and in
    order (both in `run_all.sh`): **change the README and `Test/Readme.lean` together.** End record
    `eval/m10/run_all_10b.log`.
  - **10c, the final evaluation and the limits study, is done** (NOTES.md, "10c: the final evaluation"; M10_PLAN 4 and
    7.3; `eval/m10/FINAL.md`), **accepted** (amendment 7.4). Inputs in `eval/m10/` (`sample.tsv`, `sample_L2.txt`, `specs_*.jsonl`,
    `ref_*.jsonl`, md5 sums in `inputs_md5.txt` and NOTES), runs in `eval/m10/runs/<part>/` (check, off, defaults, bang,
    L1, L2). Harness: a spec's `solver_s` and `loop_s` (`Test/EvalRun.lean`), the driver's 10c stop rules with
    `SOLVE_BY_SAT_EVAL_M10=<expect.jsonl>` (exit 19; modes plain, regr, same), `Test/m10c_run.py`. **The default `timeout`
    stays 60 s, final** (7.4); the README says a longer limit lets memory grow (NOTES.md, "10c end").
  - **10d, the owner's testing** (M10_PLAN 5): the owner tests from `README.md` alone in a project requiring
    `rev = "m10"` and writes findings in `TESTING.md`; Claude sorts each (bug, confusing message or document, limitation,
    wish) and fixes bugs in 10d-fix with a regression test each and the full `run_all`; wishes go to `LATER.md`. Then 10e,
    the release.
  - **10d-fix, the first findings, is done** (NOTES.md, "10d-fix: the first findings"; M10_PLAN 7.5), waiting for the
    owner. The list `[…]` is optional. The `exact` suggestion is printed with inaccessible names exposed (offered as
    `(expose_names; exact …)`) and beta-reduced (fallback: unreduced); when left out, the summary says why. **Nothing a
    call starts outlives it**: the encoder is generic in its base monad (`MonadEncStop`; `CnfT m`, `EncT m`; `encode` in
    `Id`, `encodeStop` in `StopIO`, the gadgets `CNF.addClauseT`, … with the old names kept in `CnfM`) and checks every
    4,096 clauses and 16,384 variables; `encodeTask` stops its task and waits for it; `encodingsRunning`,
    `phaseStartEncodings`, `stageLog` for the tests; testing-only `solve_by_sat.stopMutant`
    (`encoder`/`wait`/`solverLimit`). The compiler and decoder read constants with `getConstVal` (`getConstInfo` waits
    for a theorem's proof, uncancellable). CaDiCaL gets `-t` (seconds left, rounded up, + 2); `c UNKNOWN` with exit 0 is
    the time limit. README: "Before you use it", the troubleshooting entry for a busy computer. CNFs unchanged
    (off-switch scripts byte-identical). End record `eval/m10/run_all_10dfix.log`.
  - **10d-fix-2, findings 3 to 5 and the features, is done** (NOTES.md, "10d-fix-2: findings 3 to 5 and the
    features"; M10_PLAN 7.6), waiting for the owner. **Tests set options with `set_option solve_by_sat.X v in`**, not as
    call options (the changeover). Finding 3 (not reproduced here; the solver is started by `fork`, refused under
    `vm.overcommit_memory = 0` when the worker reserves more than memory and swap): every error while solving ends the
    call with N, the stage, what to do and the summary (`runSolverStaged`, testing-only `solveErrorMutant`); in
    `solve_by_sat!` an error in phase 1 gives way to phase 2; proposal not built: `posix_spawn` through C FFI. Finding 5:
    the pinned call leaves out an empty list. Features: **grouped options** `(rewrite := false|iff|true|middle|liberal)`,
    `(cases := false|true|induction|[p…])`, `(classical := false|byCases|byContra|true)`, any order, a repeated one an
    error (testing-only `argsMutant`); the single switches are settings only; phase 2 raises `rewrite` to `middle` and
    `cases` to `induction`. **`@[solve_by_sat]`** (core label attribute; local, scoped, `[-solve_by_sat]`; `only`; a
    tagged constant the compiler rejects is left out with a note). **`solve_by_sat_export "path" … (nodes := N)`** and
    **`solve_by_sat_import`** (DIMACS with a header and FNV-1a fingerprint; every clause checked; testing-only
    `importMutant`; paths relative to the project's root). README: option tables, "Settings for advanced use", tagging,
    export, finding 4's tip (`MyNat`). Measurement `eval/m10/fix2/CHAINS.md`. CNFs unchanged. End record
    `eval/m10/run_all_10dfix2.log`.
  - **10d-fix-3, the solver without a fork, is done** (NOTES.md, "10d-fix-3: the solver without a fork"; M10_PLAN 7.7),
    waiting for the owner. **`lakefile.lean` replaces `lakefile.toml`** (TOML cannot build C). `SolveBySat/c/spawn.c`
    (built by `buildLeanO` with the toolchain's `clang`, which has no system headers: the file declares its own POSIX
    prototypes; linked by `moreLinkObjs` into the library's static and shared libraries, not the per-module ones, so no
    module of `SolveBySat` may run the solver at elaboration) starts the solver with `posix_spawnp`, output in two
    temporary files; `IO.Process.spawn` where `posix_spawn` is missing (chosen when the C file is compiled). Interpreted
    `lake env lean` (no `--plugin`) cannot run the solver. Start record `solverStarts`; testing-only
    `solve_by_sat.spawnMutant` (`"fork"`). Finding 3 checked under `vm.overcommit_memory = 0` and 1
    (`eval/m10/fix3/spawncheck_oc*.txt`). Fresh project from git: `eval/m10/fix3/fresh_project.txt`. CNFs unchanged.
    End record `eval/m10/run_all_10dfix3.log`.
  - **10d-fix-4, the third round's fixes and long runs, is done** (NOTES.md, "10d-fix-4: the third round's fixes, and
    long runs"; M10_PLAN 7.8), waiting for the owner. Checks Q1 to Q4 (`eval/m10/fix4/checks.txt`: Claude's proof of
    `my_mul_left_cancel` compiles; `T.C.inj` and `f.eq_k` are accepted; a lemma by `Iff.rfl` replaces `unfold`). **A bare
    `lake env lean` now ends the call with an error** before the solver starts (`nativeCodeLoaded`, `ensureNativeCode`;
    testing-only `solve_by_sat.nativeMutant`), where Lean used to abort. README: the row "Constructor facts", three tips,
    the troubleshooting entry. `reserve.c` is `Test/c/m10_reserve.c`; the system-settings rule. CNFs unchanged. End record
    `eval/m10/run_all_10dfix4.log`. Long runs (`eval/m10/long/LONG.md`, 46.5 h, no stop): group L 8 of 14 proved, group C
    6 of 10 (C7 to C10, `solve_by_sat!`, no proof at N ≤ 8, time limit at N = 9).
  - **10d is over** (M10_PLAN 7.9). **10e-1, the last checks, is done** (NOTES.md, "10e-1: the last checks"), waiting for
    the owner; then 10e-2 merges and tags `v1.0.0`. The version is 1.0.0 (`lakefile.lean` and `packageVersion` in
    `Tactic.lean`; `Test/M10Export.lean` checks that they agree). `ENCODER.md` (the owner's and Claude's guide to the
    encoder; its corrections are made in the claude.ai project, not here): its section 12 is compiled by
    `Test/Encoder.lean`, and what the encoder contradicts is listed in NOTES.md. Platform check
    (`eval/m10/platforms/PLATFORMS.md`): Linux x86-64 and arm64 and macOS arm64 pass; **Windows does not build** (a
    per-module DLL cannot leave `spawn.c`'s symbols undefined), not fixed for 1.0.0. End record
    `eval/m10/run_all_10e1.log`.
- Milestone 9 rules (for reference): M9_PLAN section 1 ("Rules carried over from milestone 8") and milestone 8's.
  SPEC.md is revised in the claude.ai project at the end of a milestone, not here.

### Harness notes (milestones 7 to 9)

- **The harness's own default for the flags is off**, unlike the tactic's:
  `SOLVE_BY_SAT_EVAL_FLAGS=nodeBounds,exclusivePairs` sets them for `eval_run run|sizes` (unset: both off, so
  milestone 7 and 8a runs rebuild their CNFs). Since 9a-1 the same variable carries the compiler options:
  `iffEq` in it sets `CompileOptions.iffEq` for `eval_run run|sizes` (absent: off), and a run records
  `iffeq_paths` [from H, local]. The variable is process-wide: every goal of a run, crash records
  included, gets it. Since 9a-2, `rewrite` and `noEqTrans` in it set `CompileOptions.rewrite` and `eqTrans := false`;
  a run with `rewrite` records `rules`, `rules_total`, `liberal_extra`, `rules_dropped`, … and, when proved,
  `rules_used` and `rules_used_by`; constants are accepted with `rewrite` off. `SOLVE_BY_SAT_EVAL_COMPARE=<results.jsonl>` applies 4.4's exactness stop rules (exit 9, in
  the shard and on crash records the driver writes; 6 in 8c-1). `eval_run exactness-selftest` and
  `python3 Test/eval_driver.py exactness-selftest` are in `run_all.sh`.
- The 8b and milestone 7 tools (`dimacs`, `diag-models`, `m8b_dimacs73`, `eval_scaling`, `eval_numerals`, the 8b
  hand count, `test_m4`'s milestone 4 check) pin both flags off. Exact-output Lean guards that differ under R1 are
  pinned to the flags off, each with an R1 twin.
- Tools by stage: 8a `Test/M8Rules.lean`, `Test/M8Probe.lean`, `eval_run`'s `probe` fields and `probe-rules`,
  `Test/m8a_setup.py`, `Test/m8a_run.py`, `Test/m8a_full.sh`, `Test/m8a_publish.sh`; 8b `Test/M8Diag.lean`,
  `eval_run diag | diag-models | dimacs`, `m8b_dimacs73`, `test_m8diag`, `Test/m8b_setup.py`, `Test/m8b_run.py`;
  8c-1 `eval_run sizes8c`, `eval_run diag … SETTING`, `Test/m8c1_run.py`, `Test/m8c1_full.sh`; 8c-2a
  `M8Diag.simEncode`/`r3sim`/`r3ModelCheck`, `eval_run diag … r3`, `eval_run r3-models`, `Test/m8c2a_run.py`,
  `Test/m8c2a_full.sh`; 8d `Test/m8d_run.py`, `Test/m8d_full.sh pilot|full`. Their inputs are on `m8-data`.
  Detached runs: `setsid nohup Test/m8X_full.sh … &`.
- Milestone 8 rules (for reference): as milestone 7's. Only exact reductions (M8_PLAN 3.1, 4.4); SPEC.md is
  revised in the claude.ai project, not here. Filters, seeds, sample sizes and limits were pre-registered in
  `M8_PLAN.md` and NOTES.md; a decoder failure on a satisfiable CNF, or a §2.5 stop rule, stops the run.

## Running the evaluation

- `python3 Test/eval_driver.py specs named|pilot|full OUT.jsonl` writes a spec file. Milestone 7's
  pre-registered `eval/specs_*.jsonl` files are on `m7-data`, milestone 8's (`eval/m8*/specs*.jsonl`) on `m8-data`.
- `python3 Test/eval_driver.py run SPECS OUTDIR` runs it. Only one driver may run at a
  time, enforced by `eval/.driver.lock`. Run it in the background: a full run takes
  hours. Resume by running the same command again.
- Results go to `OUTDIR/results.jsonl`, one line per goal. Crash records are written by
  the driver. Exit code 3 (decoder bug or solver error) or 4 (harness error) means stop
  and investigate.

## Lessons from this machine

- `ulimit -v` cannot cap memory here: the import reserves more than 4 GB of address space
  for about 0.7 GB resident. Use the cgroup (already in the driver).
- Never `pkill -f` with a pattern that appears in your own shell command: it kills the
  shell. Kill by PID, or use patterns anchored at the start of the target's command line.
- An orphaned shard plus a new run once exhausted RAM and forced a reboot. The driver now
  takes a lock and its children die with it (`PR_SET_PDEATHSIG`); keep it that way.
- `/tmp` may be a tmpfs (RAM). Solver inputs go to `OUTDIR/tmp` on disk.
- Bash reads a script while it runs: never edit `Test/run_all.sh` (or rebuild what it runs) while it is running. Do not
  rebuild `eval_run` while a detached run uses it.
- The toolchain's `clang` (Lake's `buildLeanO`) has no system C headers: C files in the package declare what they use.
- In Lean 4.36 `try … catch` in `MetaM` does not catch heartbeat or recursion-depth
  exceptions; use `tryCatchRuntimeEx`.
- CaDiCaL 2.1.2 at its `-t` limit prints `c UNKNOWN` (a comment line) and exits 0.
- The elaborator runs tactics with `foApprox` and `ctxApprox` on; a bare `MetaM` (the
  harness's `runMeta`, the test executables) has them off. Code that must behave as the
  tactic does sets its configuration itself (as `decode` now does).
