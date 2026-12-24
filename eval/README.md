# eval/

The evaluations of milestones 7, 8, 9 and 10 produced about 71 MB, 33 MB, 99 MB and 16 MB of data: run folders, corpus and
annotation files, specs, sizes, models, scaling data and forest dumps. On `main` this folder keeps only the
reports, the scripts that write them, and the fixtures that the acceptance tests read.

| on `main` | what it is |
| --- | --- |
| `report.py` | writes `EVAL.md` (milestone 7) |
| `merge.py` | the merge rule of the 10.7 rerun (NOTES.md, "10.7: merge rule") |
| `reviews/` | the hand reviews of milestone 7 (7d-1 and 7d-2) |
| `m8a/PROBE.md`, `m8a/report.py` | 8a, the rewriting probe |
| `m8b/DIAG.md`, `m8b/report.py` | 8b, the measurements |
| `m8c1/SCALE.md`, `m8c1/report.py` | 8c-1, node bounds (R1) and exclusive pairs (R2) |
| `m8c2a/R3SIM.md`, `m8c2a/report.py` | 8c-2a, the R3 simulation |
| `m8d/EVAL8.md`, `m8d/report.py` | 8d, the evaluation of the tactic as users run it |
| `m8b/specs_named_dimacs.jsonl`, `m8b/dimacs_md5.txt` | **test fixtures** (below) |
| `run_all_m8_merge.log` | the log of `Test/run_all.sh` on the merged tree (NOTES.md, "End of milestone 8") |
| `m9a1/CHECKS.md` | 9a-1, the 8a checks with `iffEq` (written by `Test/m9a1_check.py`) |
| `m9a2/RULES.md`, `m9a2/report.py` | 9a-2, equality rules made per use |
| `m9a3/EVAL9A.md`, `m9a3/report.py` | 9a-3, the evaluation of rewriting |
| `m9a4/TRIM.md`, `m9a4/report.py` | 9a-4, trimming |
| `m9b/EVAL9B.md`, `m9b/report.py` | 9b, cases (family 1) |
| `m9bm/MEASURE.md`, `m9bm/report.py` | 9b-m, the new machine, memory reruns, the liberal variant |
| `m9a5/SELECT.md`, `m9a5/report.py` | 9a-5, selection breadth |
| `m9c/EVAL9C.md`, `m9c/report.py` | 9c, induction (family 2) |
| `m9c2/EVAL9C2.md`, `m9c2/report.py` | 9c-2, listed principles and proof fields |
| `m9b2/EVAL9B2.md`, `m9b2/report.py` | 9b-2, proof by contradiction and case splits |
| `m9end/lean_suite/SUMMARY.txt` | the defaults stage: the Lean suite, every option off against the defaults (written by `Test/m9end_lean.sh`) |
| `m9end/run_all_pinned.log`, `m9end/run_all_end.log` | the defaults stage: `run_all` with the tests pinned before the change, and its end record |
| the milestone 9 fixtures (below) | **test fixtures** |
| `run_all_m9_merge.log` | the log of `Test/run_all.sh` on the merged tree (NOTES.md, "End of milestone 9") |
| `m10/FINAL.md`, `m10/report.py` | 10c, the final evaluation and the limits study |
| `m10/fix2/CHAINS.md`, `m10/fix2/chains_report.py` | 10d-fix-2, chains of rewrites |
| `m10/long/LONG.md`, `m10/long/report.py` | 10d-fix-4, the long runs |
| `m10/platforms/PLATFORMS.md` | 10e-1, the platform check (written by hand; its logs are on the tag) |
| `m10/platforms/v1.0.0/` | the logs of the platform check of the release (NOTES.md, "After the tag") |
| `m10/encoder/Example.lean`, `m10/encoder/example.txt` | 10e-1, the data behind `ENCODER.md`'s section 12 |
| `m10/TESTING.md`, `m10/owner/` | 10d, the owner's findings and test files |
| `m10/fix4/checks.txt` | 10d-fix-4, the checks Q1 to Q4 on the third round's findings |
| `m10/fix2/forktest.txt`, `m10/fix3/spawncheck_oc0.txt`, `m10/fix3/spawncheck_oc1.txt` | when Linux refuses a fork, and the solver's start checked under `vm.overcommit_memory` 0 and 1 (cited by SPEC.md 3.1) |
| `m10/run_all_10e1.log` | 10e-1's end record of `run_all`, the one the release record is compared with |
| `run_all_m10_merge.log` | the release record: `Test/run_all.sh` on the merged tree (NOTES.md, "End of milestone 10") |

**Fixtures.** `Test/m8c1_offswitch.sh`, which `Test/run_all.sh` runs, writes the 54 DIMACS encodings of
`m8b/specs_named_dimacs.jsonl` (the 36 named cases at their milestone 7 N) and of the SPEC 7.3 examples with
both milestone 8 flags off, and checks them against the md5 sums in `m8b/dimacs_md5.txt` (8b's encodings,
which equal those of `SolveBySat` at `5820197`). Without these two files the off-switch test cannot run, so
they stay on `main`.

Milestone 9's fixtures, read by the scripts that `Test/run_all.sh` runs (each is kept at its path):

| fixture | read by |
| --- | --- |
| `m9a4/specs_offswitch.jsonl` (the 20 specs) | `m9a4`, `m9b`, `m9a5`, `m9c`, `m9c2`, `m9b2` `_offswitch.sh` |
| `m9a4/offswitch_md5.txt`, `m9b/offswitch_md5.txt`, `m9a5/offswitch_md5.txt`, `m9c2/offswitch_md5.txt`, `m9b2/offswitch_md5.txt` | the off-switches: the md5 sums of the 20-spec DIMACS before each stage (`m9c_offswitch.sh` reads `m9a5`'s) |
| `m9a3/specs.jsonl`, `m9a3/expect.jsonl` | `Test/m9a3_stopcheck.sh` (one spec and its expectation, for the driver's stop rules) |
| `m9a4/expect.jsonl` (with `m9a3/specs.jsonl`) | `Test/m9a4_stopcheck.sh` |
| `m9b/specs_R.jsonl`, `m9b/expect.jsonl` | `Test/m9b_stopcheck.sh` |
| `m9b/bench.jsonl`, `m9c/bench2.jsonl`, `m9c2/bench3.jsonl`, `m9b2/bench4.jsonl` | the manifests of the four benchmarks (`Test/MathBench*.lean`), kept with them |

The driver's other self-tests (`Test/eval_driver.py …-selftest`) and the differentials build their inputs
themselves. No other test reads a file under `eval/`; milestone 10's tests read none (`Test/Encoder.lean` reads
`ENCODER.md`, `Test/M10Export.lean` writes its files under `.lake/`).

## Where the data is

- **Milestone 7:** annotated tag `m7-data` (the head of branch `eval-m7`, an archive). NOTES.md, "End of
  milestone 7: spec, archive tag and merge", lists every path removed from `main`, with its size.
- **Milestone 8:** annotated tag `m8-data` (the head of branch `m8`, an archive). NOTES.md, "End of
  milestone 8: spec, archive tag and merge", lists the paths removed from `main`, with their sizes.
- **Milestone 9:** annotated tag `m9-data` (the head of branch `m9`, an archive). NOTES.md, "End of
  milestone 9: spec, archive tag and merge", lists the paths removed from `main`, with their sizes.
- **Milestone 10:** annotated tag `m10-data` (the head of branch `m10`, an archive). NOTES.md, "End of
  milestone 10: the release", lists the paths removed from `main`, with their sizes.

The reports regenerate on their tag, not on `main`, because each `report.py` reads the data files.

```sh
git fetch origin --tags
git worktree add ../m7-data m7-data       # milestone 7
(cd ../m7-data && python3 eval/report.py && git diff --exit-code EVAL.md)

git worktree add ../m8-data m8-data       # milestone 8
cd ../m8-data
python3 eval/m8a/report.py                # PROBE.md
python3 eval/m8b/report.py                # DIAG.md
python3 eval/m8c1/report.py               # SCALE.md
python3 eval/m8c2a/report.py              # R3SIM.md
python3 eval/m8d/report.py                # EVAL8.md
git diff --exit-code eval/                # each must equal the committed one
```

```sh
git worktree add ../m9-data m9-data       # milestone 9
cd ../m9-data
python3 Test/m9a1_check.py ../m8-data     # m9a1/CHECKS.md (needs the m8-data worktree above)
python3 eval/m9a2/report.py               # RULES.md
python3 eval/m9a3/report.py               # EVAL9A.md
python3 eval/m9a4/report.py               # TRIM.md
python3 eval/m9b/report.py                # EVAL9B.md
python3 eval/m9bm/report.py               # MEASURE.md
python3 eval/m9a5/report.py               # SELECT.md
python3 eval/m9c/report.py                # EVAL9C.md
python3 eval/m9c2/report.py               # EVAL9C2.md
python3 eval/m9b2/report.py               # EVAL9B2.md
git diff --exit-code eval/                # each must equal the committed one
```

```sh
git worktree add ../m10-data m10-data     # milestone 10
cd ../m10-data
python3 eval/m10/report.py                # FINAL.md
python3 eval/m10/fix2/chains_report.py    # fix2/CHAINS.md
python3 eval/m10/long/report.py           # long/LONG.md
python3 eval/m10/precompile/report.py     # precompile/MEASURE.md (on the tag only)
git diff --exit-code eval/                # each must equal the committed one
```

`m9end/lean_suite/SUMMARY.txt` is not regenerated from stored data: `Test/m9end_lean.sh` reruns the measurement
(about 1 h) and writes it with its logs; the two `run_all` logs are records.

Remove a worktree with `git worktree remove ../m9-data` (or `../m10-data`, `../m8-data`, `../m7-data`) when you are done.

On `main`, where the data is absent, milestone 7's `report.py` and each milestone 8 `report.py` check first that the data files they read
are present, and otherwise print that the data is on tag m7-data or m8-data ("see eval/README.md") and exit
with code 1, writing nothing. (Before milestone 9, `m8c1/report.py` and `m8c2a/report.py` overwrote their
reports with a "No data" stub; NOTES.md, "End of milestone 8".) Each milestone 9 `report.py` does the same:
it lists the missing files, says the data is on tag m9-data, and exits with code 1, writing nothing;
`Test/m9a1_check.py` fails reading `../m8-data` before it writes. The three milestone 10 ones do the same, and name
tag m10-data.

The commands that made the data (`Test/eval_driver.py`, `Test/m8*_run.py`, `Test/m8*_full.sh`, `Test/m9*_run.py`,
`Test/m9*_setup.py`, `Test/m9*_full.sh`, `Test/m10c_run.py`, and the
executables in `lakefile.lean`) are on `main` too, but their inputs (the specs, the corpus, `inputs/`) are
only on the tags.
