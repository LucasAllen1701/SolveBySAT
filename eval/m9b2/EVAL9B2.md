# 9b-2: case splits on a proposition and proof by contradiction (M9_PLAN 6.12, 6.13)

Written by `eval/m9b2/report.py` from the data files of `eval/m9b2/` and 9a-5's `eval/m9a5/runs/`. The design and the argument are in NOTES.md ("9b-2").

## The groups

- **Group B4**: the classical benchmark `Test/MathBench4.lean`, 24 goals, in four settings.
- **Group F3**: empty, no runs (the section below).
- **Group B**: 9b's benchmark, 40 goals; **group R**: 9b's 400 specs. Both against 9a-5's same-machine strict runs (`strict_B`, `strict_R`: iffEq, rewrite, cases, rewriteTrim).
- Limits: solver 20 s per call, N loop 120 s, watchdog 300 s, N from 1 to 10, memory cap 10 GB; node bounds, exclusive pairs and `rewriteTrim` on.
- Stops: 0.

## Group F3: an empty population

6.12's group F3 is the main-run goals that the compiler accepted, not proved in milestone 7, whose E5 obstacles all lie in families 3A, 1 and 2, with at least one classical constant. Computed with E5's own code (m7-data `eval/report.py`), its population is **0 in Tier A and 0 in Tier B**, so the sample (`sample_F3.tsv`) has 0 lines and the group has no runs (the owner's decision, 6 December 2026: no substitute group).

E5's families of the classical constants: `Classical.byCases` 1, `Classical.byContradiction` 1, `Classical.em` out, `Classical.not_not` out, `Decidable.byCases` 1, `Decidable.byContradiction` 1, `Decidable.em` out, `Decidable.not_not` out.

The population goals with a classical constant among their obstacles, whatever their other obstacles:

| tier | population | with a classical constant | in F3 |
| --- | ---: | ---: | ---: |
| A | 2,588 | 128 | 0 |
| B | 1,867 | 79 | 0 |

Their classical constants (goals):

| constant | Tier A | Tier B |
| --- | ---: | ---: |
| `Classical.byContradiction` | 3 | 0 |
| `Decidable.byContradiction` | 122 | 68 |
| `Decidable.not_not` | 5 | 11 |

Every one of them has an obstacle out of reach, other than the classical constants themselves (goals with 1, 2, 3 or more: Tier A 39, 33, 56; Tier B 49, 13, 15; with none: Tier A 0, Tier B 2, each kept out by an out-of-reach classical constant). The out-of-reach obstacles in at least 5 goals:

| obstacle | Tier A goals | Tier B goals |
| --- | ---: | ---: |
| `of_decide_eq_true` | 123 | 68 |
| `ite_eq_left` | 21 | 9 |
| `ite_eq_right` | 21 | 8 |
| `dite_eq_right` | 16 | 3 |
| `dite_eq_left` | 14 | 0 |
| `Lean.Omega.Decidable.and_not_or_not_and_of_not_iff` | 11 | 2 |
| `Subtype.property` | 6 | 5 |
| `Eq.mpr_prop` | 8 | 2 |
| `Std.Total.total` | 3 | 6 |
| `Decidable.imp_iff_not_or` | 3 | 5 |
| `Nat.recAux` | 7 | 1 |
| `WellFounded.Nat.fix` | 8 | 0 |
| `funext` | 6 | 2 |
| `Lean.Omega.and_not_not_of_not_or` | 6 | 1 |
| `Nat.casesAuxOn` | 5 | 2 |
| `iff_and_self` | 3 | 4 |
| `Lean.Omega.Decidable.or_not_not_of_not_and` | 5 | 0 |

## Outcomes per group and setting

| part | setting | runs | proved | no_proof_le_Nmax | timeout |
| --- | --- | ---: | ---: | ---: | ---: |
| B4_off | every milestone 9 option off | 24 | 0 | 24 | 0 |
| B4_bcc | byContra, byCases | 24 | 15 | 7 | 2 |
| B4_rwcbcc | iffEq, rewrite, cases, byContra, byCases | 24 | 19 | 2 | 3 |
| B4_rwcbcci | iffEq, rewrite, cases, byContra, byCases, induction | 24 | 21 | 0 | 3 |
| B | 9b's B_all (iffEq, rewrite, cases) with byContra, byCases | 40 | 21 | 0 | 19 |
| R | 9b's R (iffEq, rewrite, cases) with byContra, byCases | 400 | 187 | 5 | 208 |

## Proved at N

| part | N = 1 | N = 2 | N = 3 | N = 4 | N = 5 | N = 6 | N = 7 | N = 8 | N = 9 | N = 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B4_off | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B4_bcc | 1 | 0 | 0 | 1 | 4 | 4 | 4 | 0 | 1 | 0 |
| B4_rwcbcc | 1 | 0 | 0 | 1 | 4 | 4 | 5 | 1 | 2 | 1 |
| B4_rwcbcci | 1 | 0 | 0 | 1 | 4 | 4 | 6 | 1 | 3 | 1 |
| B | 0 | 0 | 11 | 2 | 5 | 1 | 1 | 0 | 1 | 0 |
| R | 53 | 42 | 33 | 27 | 18 | 9 | 2 | 3 | 0 | 0 |

## Rules used by the proofs, by kind

Nodes of the decoded proofs, summed over the proved runs. *Excluded middle*: elimination nodes of an excluded-middle clause (a split `p ∨ ¬p`); *byContra*: contradiction rules; *¬tgt*: uses of the hypothesis `¬tgt(g)` (each resumes g). The 9b eliminations exclude the excluded-middle splits.

| part | proved | excluded middle | proofs with one | byContra | proofs with one | ¬tgt | Or.elim | Exists.elim | False.elim | induction rules | subst | congr | refl | symm | trans | proofs with a generated rule | propext nodes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B4_off | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B4_bcc | 15 | 3 | 3 | 13 | 12 | 16 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B4_rwcbcc | 19 | 5 | 5 | 14 | 13 | 19 | 3 | 0 | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| B4_rwcbcci | 21 | 3 | 3 | 18 | 17 | 26 | 3 | 0 | 1 | 2 | 1 | 0 | 0 | 0 | 0 | 1 | 0 |
| B | 21 | 0 | 0 | 3 | 3 | 0 | 8 | 3 | 2 | 0 | 3 | 0 | 0 | 1 | 0 | 3 | 0 |
| R | 187 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 12 | 85 | 3 | 7 | 8 | 76 | 19 |

## The benchmark B4, goal by goal

Label, hand count, split and candidate status: from `eval/m9b2/bench4.jsonl` (written with the benchmark, before any 9b-2 code).

| goal | area | label | hand count | split (candidate) | B4_off | B4_bcc | B4_rwcbcc | B4_rwcbcci |
| --- | --- | --- | ---: | --- | --- | --- | --- | --- |
| `contra_dne` | proof by contradiction | byContra | 4 | – | no proof ≤ 10 | proved N = 4 | proved N = 4 | proved N = 4 |
| `contra_contrapos` | proof by contradiction | byContra | 5 | – | no proof ≤ 10 | proved N = 5 | proved N = 5 | proved N = 5 |
| `contra_peirce` | proof by contradiction | byContra | 6 | – | no proof ≤ 10 | proved N = 6 | proved N = 6 | proved N = 6 |
| `contra_not_forall` | proof by contradiction | byContra | 7 | – | no proof ≤ 10 | proved N = 7 | proved N = 7 | proved N = 7 |
| `contra_forall_of_not_exists` | proof by contradiction | byContra | 5 | – | no proof ≤ 10 | proved N = 5 | proved N = 5 | proved N = 5 |
| `contra_le_of_not_lt` | proof by contradiction | byContra | 5 | – | no proof ≤ 10 | proved N = 5 | proved N = 5 | proved N = 5 |
| `contra_le_trans` | proof by contradiction | byContra | 7 | – | no proof ≤ 10 | proved N = 7 | proved N = 7 | proved N = 7 |
| `contra_irrefl` | proof by contradiction | byContra | 5 | – | no proof ≤ 10 | proved N = 5 | proved N = 5 | proved N = 5 |
| `split_basic` | case splits on a proposition | byCases | 6 | `A` (yes) | no proof ≤ 10 | proved N = 6 | proved N = 6 | proved N = 6 |
| `split_imp_not_or` | case splits on a proposition | byCases | 7 | `A` (yes) | no proof ≤ 10 | proved N = 7 | proved N = 7 | proved N = 7 |
| `split_em` | case splits on a proposition | byCases | 6 | `A` (yes) | no proof ≤ 10 | proved N = 1 | proved N = 1 | proved N = 1 |
| `split_le_exists` | case splits on a proposition | byCases | 9 | `x ≤ y` (yes) | no proof ≤ 10 | proved N = 9 | proved N = 9 | proved N = 9 |
| `split_le_or_lt` | case splits on a proposition | byCases | 7 | `x ≤ y` (yes) | no proof ≤ 10 | proved N = 7 | proved N = 7 | proved N = 7 |
| `split_eq_trichotomy` | case splits on a proposition | byCases | 7 | `a = b` (yes) | no proof ≤ 10 | timeout at N = 7 | timeout at N = 7 | timeout at N = 6 |
| `split_eq_cases` | case splits on a proposition | byCases | 6 | `a = b` (yes) | no proof ≤ 10 | proved N = 6 | proved N = 6 | proved N = 6 |
| `split_not_candidate` | case splits on a proposition | byCases | 6 | `P n` (no: P n occurs only as P ?n, with h1's and h2's clause variable) | no proof ≤ 10 | proved N = 6 | proved N = 6 | proved N = 6 |
| `mixed_contra_or` | classical proofs combined | byContra+cases | 8 | – | no proof ≤ 10 | no proof ≤ 10 | proved N = 8 | proved N = 8 |
| `mixed_split_or` | classical proofs combined | byCases+cases | 9 | `A` (yes) | no proof ≤ 10 | no proof ≤ 10 | proved N = 9 | proved N = 9 |
| `mixed_contra_rewrite` | classical proofs combined | byContra+rewrite | 7 | – | no proof ≤ 10 | no proof ≤ 10 | proved N = 7 | proved N = 7 |
| `mixed_split_rewrite` | classical proofs combined | byCases+rewrite | 7 | `b = a` (yes) | no proof ≤ 10 | no proof ≤ 10 | timeout at N = 7 | timeout at N = 7 |
| `mixed_contra_induction` | classical proofs combined | byContra+induction | 7 | – | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 | proved N = 7 |
| `mixed_split_induction` | classical proofs combined | byCases+induction | 9 | `Q` (yes) | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 | proved N = 9 |
| `mixed_split_exists` | classical proofs combined | byCases+cases | 9 | `R` (yes) | no proof ≤ 10 | timeout at N = 10 | timeout at N = 8 | timeout at N = 8 |
| `mixed_contra_lt_or_ge` | classical proofs combined | byContra+cases | 10 | – | no proof ≤ 10 | no proof ≤ 10 | proved N = 10 | proved N = 10 |

Proved, by area:

| area | goals | B4_off | B4_bcc | B4_rwcbcc | B4_rwcbcci |
| --- | ---: | ---: | ---: | ---: | ---: |
| case splits on a proposition | 8 | 0 | 7 | 7 | 7 |
| classical proofs combined | 8 | 0 | 0 | 4 | 6 |
| proof by contradiction | 8 | 0 | 8 | 8 | 8 |

Proofs against the hand count (proved runs only): the found N below, at or above the hand count.

| part | below | at | above |
| --- | ---: | ---: | ---: |
| B4_off | 0 | 0 | 0 |
| B4_bcc | 1 | 14 | 0 |
| B4_rwcbcc | 1 | 18 | 0 |
| B4_rwcbcci | 1 | 20 | 0 |

## The byCases candidates per spec

The number of excluded-middle clauses a compilation made (`em_candidates`), per spec, in the runs with `byCases`, and in the sizes of group R; and their scopes, summed.

| where | specs | candidates per spec | global | local to a goal position | local to a case position | left out |
| --- | ---: | --- | ---: | ---: | ---: | ---: |
| B4_bcc | 24 | median 3, quartiles 2 and 3, from 1 to 5 | 0 | 64 | 0 | 0 |
| B4_rwcbcc | 24 | median 3, quartiles 2 and 3, from 1 to 7 | 0 | 64 | 6 | 0 |
| B4_rwcbcci | 24 | median 3, quartiles 2 and 4, from 1 to 16 | 0 | 64 | 28 | 0 |
| B | 40 | median 4, quartiles 3 and 5, from 1 to 8 | 0 | 122 | 42 | 0 |
| R | 400 | median 2, quartiles 1 and 3, from 0 to 25 | 19 | 923 | 13 | 33 |
| sizes R (rwtrimcasesbcc) | 400 | median 2, quartiles 1 and 3, from 0 to 25 | 19 | 923 | 13 | 33 |

The candidates left out, by reason (summed over the rows above): it mentions a hypothesis 66. A candidate whose expression mentions a hypothesis (a local proof, as in a dependent type) has no excluded-middle clause; an internal error is never a reason (it stops the compilation).

Contradiction rules made per spec (`contra_rules`):

| where | specs | rules per spec |
| --- | ---: | --- |
| B4_bcc | 24 | median 4, quartiles 4 and 7, from 2 to 16 |
| B4_rwcbcc | 24 | median 7, quartiles 4 and 9, from 2 to 36 |
| B4_rwcbcci | 24 | median 8, quartiles 5 and 10, from 2 to 53 |
| B | 40 | median 14, quartiles 9 and 18, from 4 to 31 |
| R | 400 | median 15, quartiles 11 and 22, from 2 to 172 |
| sizes R (rwtrimcasesbcc) | 400 | median 15, quartiles 11 and 22, from 2 to 172 |

## Clauses added per family (countOnly, N = 5, group R)

Pooled over the specs measured in both settings (status ok in both): 9b's setting (`rwtrimcases`: iffEq, rewrite, rewriteTrim, cases) and 9b-2's (`rwtrimcasesbcc`: the same with byContra and byCases).

400 of 400 specs measured in both settings.

| family | 9b | 9b-2 | added | ratio |
| --- | ---: | ---: | ---: | ---: |
| 1 node assignment | 154,118 | 371,670 | 217,552 | 2.412 |
| 2 tree shape | 168,275 | 391,996 | 223,721 | 2.329 |
| 3 context (local hypotheses, ancestors) | 92,936 | 286,202 | 193,266 | 3.080 |
| 4 matching | 25,487,810 | 61,539,305 | 36,051,495 | 2.414 |
| 5 decomposition | 1,296,885,561 | 5,152,980,762 | 3,856,095,201 | 3.973 |
| 6 links (environment copies) | 7,623,638 | 34,516,550 | 26,892,912 | 4.528 |
| 7 eigenvariables, occurs check, scope | 10,199,110 | 17,819,575 | 7,620,465 | 1.747 |
| 8 groundness | 391,393,679 | 722,303,943 | 330,910,264 | 1.845 |
| 10 symmetry breaking | 12,644 | 12,992 | 348 | 1.028 |
| 11 node bounds | 20,567 | 107,473 | 86,906 | 5.226 |
| 12 cases (case children, resume) | 1,584 | 99,717 | 98,133 | 62.953 |
| 13 cases (case and resume links) | 183,758 | 11,737,696 | 11,553,938 | 63.876 |
| 15 contradiction (resume through ¬tgt) | 0 | 23,899 | 23,899 | – |
| **total** | 1,732,223,680 | 6,002,191,780 | 4,269,968,100 | 3.465 |

Per spec, clauses in 9b-2's setting over 9b's: median 2.467, from 1.135 to 217543.000 (`main:B/Std.WP.Id.instLawfulWPMonadAttach/3`: 1 clauses in 9b's setting, 217,543 in 9b-2's).

R1's early exit (s(root) > N, the CNF one unit clause): 2 specs in 9b's setting, 0 in 9b-2's (0 in both). With the options s(root) can be lower, so the exit is lost (NOTES.md, "9b-2", step 6: the case of a split on the root target; R1's bound is per goal position, and stays sound, only weaker).

## Group B against 9a-5's strict_B

| comparison | runs |
| --- | ---: |
| not proved in either, outcome changed, ending at a lower N | 4 |
| not proved in either, same outcome, ending at a lower N | 7 |
| proved in 9a-5, now timeout | 8 |
| proved in both, at the same N | 21 |

The runs whose result changed:

- `bench:div_mul_left`: proved at N = 6 in 9a-5, now timeout at N = 6
- `bench:div_mul_right`: proved at N = 6 in 9a-5, now timeout at N = 6
- `bench:list_mem_of_mem_cons_of_ne`: proved at N = 6 in 9a-5, now timeout at N = 5
- `bench:logic_and_or_distrib`: proved at N = 9 in 9a-5, now timeout at N = 8
- `bench:logic_exists_and`: proved at N = 6 in 9a-5, now timeout at N = 6
- `bench:order_ne_lt_or_gt`: proved at N = 9 in 9a-5, now timeout at N = 8
- `bench:order_upper_bound`: proved at N = 9 in 9a-5, now timeout at N = 9
- `bench:parity_even_mul`: proved at N = 6 in 9a-5, now timeout at N = 6

## Group R against 9a-5's strict_R

| comparison | runs |
| --- | ---: |
| not proved in either, outcome changed, ending at a lower N | 16 |
| not proved in either, outcome changed, ending at the same N | 6 |
| not proved in either, same outcome, ending at a higher N | 1 |
| not proved in either, same outcome, ending at a lower N | 148 |
| not proved in either, same outcome, ending at the same N | 32 |
| proved in 9a-5, now timeout | 10 |
| proved in both, at the same N | 186 |
| proved now, not in 9a-5 | 1 |

The runs whose result changed:

- `main:A/Int.le_of_add_le_add_left`: no proof ≤ 10 in 9a-5, proved at N = 8 now
- `main:A/Nat.add_right_comm`: proved at N = 6 in 9a-5, now timeout at N = 5
- `main:A/Std.Internal.List.getValue?_eq_some_getValueD`: proved at N = 6 in 9a-5, now timeout at N = 6
- `main:A/String.Pos.le_ofSliceFrom`: proved at N = 7 in 9a-5, now timeout at N = 7
- `main:A/String.Pos.prevn_zero`: proved at N = 6 in 9a-5, now timeout at N = 5
- `main:A/UInt8.lt_of_le_of_ne`: proved at N = 7 in 9a-5, now timeout at N = 7
- `main:B/Int.Internal.Linear.cooper_left_split_dvd/46`: proved at N = 10 in 9a-5, now timeout at N = 8
- `main:B/Std.ExtDTreeMap.Const.size_insertMany_list_le/5`: proved at N = 3 in 9a-5, now timeout at N = 3
- `main:B/String.Pos.Raw.isValidForSlice_iff_isSome_utf8DecodeChar?/38`: proved at N = 4 in 9a-5, now timeout at N = 4
- `main:B/String.skipSuffixWhile_toSlice/0`: proved at N = 5 in 9a-5, now timeout at N = 5
- `main:B/UInt8.lt_of_le_of_ne/0`: proved at N = 7 in 9a-5, now timeout at N = 7

## The cost of the options on one goal: M9Lean's `m9b_nested`

`(A ∨ B) ∨ C → C ∨ B ∨ A` with `cases` at N = 9, the call of the Lean suite that ran out of 800000 heartbeats with both options on (NOTES.md, "9b-2", step 6; the suite now runs at 3200000). From `eval/m9b2/profile_m9b_nested.txt` (`Test/M9b2Profile.lean`: the tactic's steps, no heartbeat limit; heartbeats in thousands).

| | byCases, byContra off | on |
| --- | ---: | ---: |
| outcome | proved at N = 9 | proved at N = 9 |
| compile: ms, heartbeats | 5, 17 | 24, 119 |
| encode: ms, heartbeats | 14,801, 49,932 | 420,766, 1,415,010 |
| solve: ms, heartbeats | 2,881, 6,594 | 122,157, 188,826 |
| decode: ms, heartbeats | 4, 10 | 6, 13 |
| total: ms, heartbeats | 17,691, 56,554 | 542,953, 1,603,970 |
| forest | 6 goal positions, 12 clauses, 4 case positions; elimination clauses 3; excluded-middle clauses 0; contradiction rules 0 | 49 goal positions, 118 clauses, 30 case positions; elimination clauses 16; excluded-middle clauses 7; contradiction rules 24 |
| CNF | 14107 variables, 147843 clauses | 576431 variables, 4375285 clauses |
| family 1 node assignment | 483 | 3,856 |
| family 2 tree shape | 1,375 | 7,103 |
| family 3 context (local hypotheses, ancestors) | 1,106 | 6,174 |
| family 4 matching | 10,852 | 340,390 |
| family 5 decomposition | 69,273 | 3,401,991 |
| family 6 links (environment copies) | 44,396 | 456,462 |
| family 7 eigenvariables, occurs check, scope | 2,294 | 14,862 |
| family 10 symmetry breaking | 252 | 252 |
| family 11 node bounds | 35 | 576 |
| family 12 cases (case children, resume) | 485 | 2,210 |
| family 13 cases (case and resume links) | 17,292 | 141,048 |
| family 15 contradiction (resume through ¬tgt) | – | 361 |

The encoding is most of the cost (decomposition, family 5, for the new atoms of the 7 candidates and the positions `F_g` of the 24 contradiction rules); the proof found is at the same N.

