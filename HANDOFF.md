# Handoff: read this first

Lucas Allen (the owner) and Claude · 28 December 2026 · `solve_by_sat` 1.0.0

`solve_by_sat` is an **AI-maintained project**. It was designed, built, tested and documented by AI agents (Claude, in
a claude.ai project and in Claude Code) under the direction of its owner, Lucas Allen, who makes every decision. This
note is for the next agent, or person, who works on it. Read it before changing anything; then read what it points to
for the task at hand.

## 1. What the project is

A Lean 4 tactic that turns "does this goal have a proof of at most N nodes in a fixed class, from these lemmas?" into
one SAT problem, solves it with the CaDiCaL that ships with Lean, and rebuilds a proof term that the kernel checks. The
class is backward chaining over first-order hereditary Harrop formulas, with syntactic unification, plus rewriting,
case analysis, induction and classical steps whose motives are fixed when the clauses are made.

| Read | For |
| --- | --- |
| `README.md` | the user guide: what users see, every option, every message |
| `ENCODER.md` | how the SAT problem is built, for someone who has built encoders but not this one; with a worked example |
| `SPEC.md` | the specification as built, the proof class (2.3, 2.4), every evaluation (7, 9.5 to 9.8), what changed and why (11) |
| `NOTES.md` | the implementation log: every deviation, decision and check, stage by stage. Read a stage's section before touching its code |
| `LATER.md` | the work set aside, why, and when to come back to it |
| `CLAUDE.md` | the working rules and commands for Claude Code in this repository |
| `EVAL_PLAN.md`, `M8_PLAN.md`, `M9_PLAN.md`, `M9_DESIGN.md`, `M10_PLAN.md` | the plans of milestones 7 to 10, with their amendments (the decisions, in order). All are closed |

## 2. Where it stands (28 December 2026)

- **Released as 1.0.0** on 24 December 2026: tag `v1.0.0` on `main` (`9707881`), with a GitHub release. The owner
  announced it on the Lean Zulip.
- **Lean 4.36.0**, core and `Std` only. The library is precompiled (`precompileModules`), and a small C file
  (`SolveBySat/c/spawn.c`) starts the solver with `posix_spawnp`.
- **Platforms:** tested on Linux x86-64, Linux arm64 and macOS arm64 (`.github/workflows/platforms.yml`, started by
  hand). **Windows does not build** (`LATER.md` section 8): the first thing to fix, as 1.0.1.
- **Coverage** (the final evaluation, `eval/m10/FINAL.md`): on 600 sampled goals from Lean core and `Std` with the
  lemmas their proofs use, the defaults prove 41.3% of the goals from inside proofs and 9.3% of theorem statements.
- **The bottleneck is solving.** Groundness and decomposition are 85 to 97% of the clauses (SPEC 7.5), and on long
  proofs the solver's time dominates; most of a search's time goes into showing that no smaller proof exists (SPEC
  9.8). Proofs of more than about 8 nodes with rewriting take minutes to hours.
- **The owner's testing** (`eval/m10/TESTING.md`): 11 findings in three rounds, all triaged and decided; his test files
  are in `eval/m10/owner/`.

## 3. How the work was done

The project ran in milestones 0 to 10, each in stages. The same loop served every stage, and it is worth keeping.

1. **Design first, in writing.** A design note or a plan section says what is built, why, and how it is checked, before
   any code. An encoding change has an argument (why it keeps every proof and admits no false one) written and
   committed before its code.
2. **The owner decides.** The agent recommends, with reasons and alternatives; the owner chooses. Each decision is
   recorded as an amendment to the milestone's plan (for example `M10_PLAN.md` 7.1 to 7.10), in order, with its date.
3. **Prompts to Claude Code.** A stage is given to Claude Code as a prompt. A prompt that amends a plan carries the new
   text between `BEGIN` and `END` markers, with the md5 the plan must have afterwards, so the repository's copy is
   exactly the one decided.
4. **Claude Code implements, records and stops.** Every deviation, spec error and API correction goes into `NOTES.md`,
   and each stage ends with a Regression line and the exit status of `Test/run_all.sh`. Then it stops and reports.
5. **Check the work, not the summary.** A second agent (or the owner) checks each stage against the repository:
   recomputes the key numbers from the data files, regenerates the reports and compares md5 sums, reads the code that
   changed, and compares `run_all` logs (`Test/m10_logcmp.py`). Summaries have been wrong; data has not.
6. **Evaluations are pre-registered:** samples (seeded SHA-256 rankings), limits and stop rules are fixed before any
   run, and a change after a pilot is an amendment that repeats every affected run.
7. **Close a milestone by archive and merge:** the data on an annotated tag (`m7-data` to `m10-data`), a true merge
   into `main` keeping only the reports and the fixtures, and `run_all` on the merged tree.

## 4. Standing rules

- Do not widen the scope without the owner's decision.
- **The CNF changes only on purpose.** Every refinement and option has an off-switch that gives the earlier CNF byte
  for byte, checked by the off-switch scripts. A new reduction must be exact (it keeps every answer and every least N),
  argued in writing, and tested.
- A decoder failure on a satisfiable CNF is a bug in the compiler or the encoder: find it, do not work around it.
- Never weaken or delete a test to make it pass. Every new safeguard gets a mutation check that shows the tests detect
  its removal.
- Check every Lean API name against the pinned toolchain.
- Tests set their options explicitly (`pin_option`, `Pin.m9Off`); no test relies on a default.
- Change a document and its test together: the README's Lean blocks are compiled by `Test/Readme.lean`
  (`Test/readme_check.py`), and `ENCODER.md`'s example by `Test/Encoder.lean`.
- System settings are changed only by the owner. Never commit to the archive branches, and never move or delete a
  pushed tag.

## 5. Lessons worth keeping

- **Pairwise checks are not joint checks.** The first design precomputed unification pair by pair, and accepted proofs
  that do not exist. Unification now lives inside the SAT problem (`ENCODER.md` section 3).
- **Look for clauses that are false in every model.** Node bounds that follow from the structural clauses alone removed
  about half of large CNFs, exactly; most other "reductions" measured were nearly empty, or unsound.
- **Measure before building, with a pre-registered go or no-go rule.** It kept several expensive builds from starting.
- **The decoder and the kernel are the safety net** for soundness; reviewing failures by hand is the only net for
  completeness.
- **Test as a user does.** The evaluations ran the tactic from compiled harnesses, one goal at a time; the owner's
  testing in an editor found what they could not: interpreted code 60 times slower, abandoned encodings after edits,
  a fork refused under Linux's default overcommit setting, a bare `lake env lean` that aborted Lean.
- **"Stops waiting" is not "stops":** check that cancelled work actually ends.
- **Check the plan against the code,** and the summary against the data.

## 6. Environment

- **Toolchain:** Lean 4.36.0 and Lake 5.0.0; CaDiCaL 2.1.2 from the toolchain's `bin/`. At its `-t` limit, CaDiCaL
  prints `c UNKNOWN` and exits with status 0.
- **Run the tactic compiled:** in the editor, `lake build` or `lake lean`. A bare `lake env lean` loads no native code,
  and the tactic stops with an error. `Test/run_all.sh` passes the shared library as a plugin.
- **The toolchain's `clang` sees no system headers;** `spawn.c` declares its POSIX functions itself.
- **`vm.overcommit_memory`:** Linux's default (0) refuses a fork from a large process; the tactic no longer forks, but
  Lake itself can still fail with "not enough memory" on a small machine, where 1 helps.
- **Lean 4.36 details:** inside a proof, new declarations are accepted only under the theorem's prefix, so test files
  that add declarations from a tactic set `Elab.async false`; numeric name components can read back as macro scopes, so
  generated names use string components; `getConstInfo` on a theorem waits for its proof, so the tactic uses
  `getConstVal`.
- **The machines:** milestone 10 ran on an Intel Core i5-10400 (31 GiB, no swap) under a 24 GB cap, one run at a time;
  results are compared only within one machine.

## 7. What next

`LATER.md` has the list, with the reasons. Its suggested order:

1. **1.0.1: Windows** (section 8).
2. **Unfolding definitions, chosen by the solver** (section 6): small, and a first step towards section 5.
3. **Computation chosen by the solver** (section 5), **a rewrite-only search** (section 4) and **native rewrite nodes**
   (section 1). They all let the solver choose steps on terms, and should share one design, with a Python prototype
   first.
4. **Constructor facts** (section 7).
5. **The lazy option** (section 2), as a separate project: solving, not building, is the bottleneck.

Before any of it, run `Test/run_all.sh` on `main` and keep its log, so that your changes can be compared with it.
