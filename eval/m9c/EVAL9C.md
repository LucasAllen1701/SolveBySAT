# 9c: family 2, case analysis and structural induction on data (M9_PLAN 6.8, 6.9)

Written by `eval/m9c/report.py` from the data files of `eval/m9c/` and 9a-5's `eval/m9a5/runs/strict_B` and `strict_R`. The design, the argument and its two fixes (amendment 6.9) are in NOTES.md ("9c: family 2").

## The groups

- **Group B2**: the inductive benchmark `Test/MathBench2.lean`, 40 goals, in five settings.
- **Group F2**: main-run goals accepted by the compiler and not proved in milestone 7, whose E5 obstacles all lie in families 3A, 1 and 2 with at least one in family 2 (E5's own code, `m7-data` `eval/report.py`). Population: Tier A 157, Tier B 39; the sample is 100 of Tier A and 39 of Tier B.
- **Group B**: 9b's benchmark `Test/MathBench.lean`, 40 goals, 9b's B_all setting with induction.
- **Group R**: 9b's 400 specs, 9b's setting with induction.
- Limits: solver 20 s per call, N loop 120 s, watchdog 300 s, N from 1 to 10, memory cap 10 GB; node bounds, exclusive pairs and `rewriteTrim` on.
- Stops: 0.

## Outcomes per group and setting

| part | setting | runs | proved | no_proof_le_Nmax | timeout | crash |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| B2_off | every milestone 9 option off | 40 | 0 | 39 | 1 | 0 |
| B2_ind | induction | 40 | 32 | 7 | 1 | 0 |
| B2_rwc | iffEq, rewrite, cases | 40 | 1 | 33 | 6 | 0 |
| B2_rwci | iffEq, rewrite, cases, induction | 40 | 37 | 0 | 3 | 0 |
| B2_rwcim | iffEq, rewrite, cases, induction, rewriteMiddle | 40 | 36 | 0 | 4 | 0 |
| F2 | iffEq, rewrite, cases, induction | 139 | 0 | 33 | 98 | 8 |
| B | 9b's B_all (iffEq, rewrite, cases) with induction | 40 | 27 | 4 | 9 | 0 |
| R | 9b's (iffEq, rewrite, cases) with induction | 400 | 191 | 22 | 185 | 2 |

## Proved at N

| part | N = 1 | N = 2 | N = 3 | N = 4 | N = 5 | N = 6 | N = 7 | N = 8 | N = 9 | N = 10 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B2_off | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B2_ind | 0 | 1 | 2 | 10 | 8 | 6 | 3 | 1 | 1 | 0 |
| B2_rwc | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 |
| B2_rwci | 0 | 1 | 2 | 10 | 9 | 8 | 4 | 1 | 2 | 0 |
| B2_rwcim | 0 | 1 | 2 | 10 | 9 | 8 | 4 | 0 | 2 | 0 |
| F2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B | 0 | 0 | 11 | 2 | 5 | 4 | 1 | 0 | 4 | 0 |
| R | 53 | 42 | 34 | 27 | 19 | 11 | 3 | 2 | 0 | 0 |

## Rules used by the proofs, by kind

Nodes of the decoded proofs, summed over the proved runs; "proofs with" counts the proofs that use at least one. An induction rule is counted as case analysis when its eliminator is a `casesOn` (or `casesAuxOn`), and as induction otherwise. Nesting: the largest number of induction-rule nodes on one branch of a proof.

| part | proved | induction | case analysis | proofs with a rule | induction hypotheses | rule nesting 2 or more | Or.elim | Exists.elim | False.elim | subst | congr | refl | symm | trans | proofs with a generated rule | propext nodes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| B2_off | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B2_ind | 32 | 26 | 6 | 32 | 24 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B2_rwc | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 0 | 1 | 0 |
| B2_rwci | 37 | 28 | 8 | 36 | 26 | 0 | 0 | 0 | 3 | 3 | 4 | 0 | 2 | 3 | 6 | 0 |
| B2_rwcim | 36 | 28 | 8 | 36 | 26 | 0 | 0 | 0 | 3 | 2 | 4 | 0 | 1 | 3 | 5 | 0 |
| F2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B | 27 | 0 | 0 | 0 | 0 | 0 | 13 | 5 | 7 | 3 | 1 | 0 | 1 | 1 | 4 | 0 |
| R | 191 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 11 | 91 | 3 | 6 | 9 | 80 | 19 |

Induction rules made (compilations that recorded them), and the binders left out by the candidate test, by reason:

| part | runs with a rule | rules made | induction hypotheses made | binders left out |
| --- | ---: | ---: | ---: | ---: |
| B2_off | 0 | 0 | 0 | 0 |
| B2_ind | 40 | 52 | 46 | 0 |
| B2_rwc | 0 | 0 | 0 | 0 |
| B2_rwci | 40 | 52 | 51 | 0 |
| B2_rwcim | 40 | 52 | 51 | 0 |
| F2 | 123 | 226 | 131 | 87 |
| B | 23 | 50 | 75 | 0 |
| R | 326 | 770 | 579 | 291 |

Group F2's binders left out, by reason (the field's name and constructor elided):

| reason | binders |
| --- | ---: |
| the field beq | 20 |
| the field size_toArray | 18 |
| the field hash | 9 |
| the field isValidForSlice | 6 |
| the field startInclusive_le_endExclusive | 6 |
| the field den_nz | 4 |
| the field lt | 4 |
| the field succ? | 4 |
| the field isLt | 3 |
| the field max | 3 |
| the field Matches | 2 |
| the field compare | 2 |
| the field wf | 2 |
| the field div_eq_mul_inv | 1 |
| the field neg_add_cancel | 1 |
| the field valid | 1 |
| the field zero_nsmul | 1 |

## The benchmark B2, goal by goal

Label and hand count: from `eval/m9c/bench2.jsonl` (written with the benchmark, before any 9c code): what the ordinary proof needs beyond SPEC 2.2's class, and the number of nodes the hand proof would take.

| goal | area | label | hand count | B2_off | B2_ind | B2_rwc | B2_rwci | B2_rwcim |
| --- | --- | --- | ---: | --- | --- | --- | --- | --- |
| `cases_nat_zero_or_succ` | case analysis | induction | 6 | no proof ≤ 10 | proved N = 6 | no proof ≤ 10 | proved N = 6 | proved N = 6 |
| `cases_bool` | case analysis | induction | 3 | no proof ≤ 10 | proved N = 3 | no proof ≤ 10 | proved N = 3 | proved N = 3 |
| `cases_bool_eq` | case analysis | induction | 5 | no proof ≤ 10 | proved N = 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `cases_option` | case analysis | induction | 3 | no proof ≤ 10 | proved N = 3 | no proof ≤ 10 | proved N = 3 | proved N = 3 |
| `cases_option_none_or_some` | case analysis | induction | 6 | no proof ≤ 10 | proved N = 6 | no proof ≤ 10 | proved N = 6 | proved N = 6 |
| `cases_nat_pos_of_ne_zero` | case analysis | induction+cases | 5 | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `cases_bool_not_not` | case analysis | induction+rewrite | 7 | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 | proved N = 9 | proved N = 9 |
| `cases_option_ne_none` | case analysis | induction+cases | 6 | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 | proved N = 6 | proved N = 6 |
| `nat_ind` | induction on Nat | induction | 4 | no proof ≤ 10 | proved N = 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `nat_zero_add` | induction on Nat | induction+rewrite | 7 | no proof ≤ 10 | no proof ≤ 10 | timeout at N = 9 | proved N = 7 | proved N = 7 |
| `nat_const` | induction on Nat | induction | 5 | no proof ≤ 10 | proved N = 5 | timeout at N = 7 | proved N = 5 | proved N = 5 |
| `nat_mono` | induction on Nat | induction | 5 | no proof ≤ 10 | proved N = 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `nat_strict_mono` | induction on Nat | induction | 6 | no proof ≤ 10 | proved N = 6 | no proof ≤ 10 | proved N = 6 | proved N = 6 |
| `nat_alternate` | induction on Nat | induction | 5 | no proof ≤ 10 | proved N = 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `nat_zero_mul` | induction on Nat | induction | 7 | no proof ≤ 10 | proved N = 7 | timeout at N = 7 | proved N = 7 | proved N = 7 |
| `nat_le_self_bound` | induction on Nat | induction | 6 | no proof ≤ 10 | proved N = 6 | no proof ≤ 10 | proved N = 6 | proved N = 6 |
| `gen_shift` | generalised hypothesis | induction | 4 | no proof ≤ 10 | proved N = 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `gen_bool` | generalised hypothesis | induction | 4 | no proof ≤ 10 | proved N = 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `gen_list` | generalised hypothesis | induction | 4 | no proof ≤ 10 | proved N = 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `gen_twice` | generalised hypothesis | induction | 5 | no proof ≤ 10 | proved N = 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `gen_prop` | generalised hypothesis | induction | 9 | no proof ≤ 10 | proved N = 9 | no proof ≤ 10 | proved N = 9 | proved N = 9 |
| `gen_fun` | generalised hypothesis | induction | 4 | no proof ≤ 10 | proved N = 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `gen_swap` | generalised hypothesis | induction | 4 | no proof ≤ 10 | proved N = 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `gen_le` | generalised hypothesis | induction | 7 | no proof ≤ 10 | proved N = 7 | no proof ≤ 10 | proved N = 7 | proved N = 7 |
| `list_ind` | lists | induction | 4 | no proof ≤ 10 | proved N = 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `list_nil_or_cons` | lists | induction | 7 | no proof ≤ 10 | proved N = 7 | no proof ≤ 10 | timeout at N = 7 | timeout at N = 7 |
| `list_append_nil` | lists | induction+rewrite | 6 | timeout at N = 9 | timeout at N = 8 | timeout at N = 5 | timeout at N = 5 | timeout at N = 4 |
| `list_mem_nil` | lists | induction | 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 | proved N = 5 | proved N = 5 |
| `list_mem_append_right` | lists | induction+rewrite | 8 | no proof ≤ 10 | no proof ≤ 10 | timeout at N = 6 | timeout at N = 6 | timeout at N = 5 |
| `list_length_pos_of_mem` | lists | induction+cases+rewrite | 7 | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 | proved N = 7 | proved N = 7 |
| `list_rev_acc` | lists | induction | 4 | no proof ≤ 10 | proved N = 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `list_forall_mem` | lists | induction | 6 | no proof ≤ 10 | proved N = 6 | no proof ≤ 10 | proved N = 6 | proved N = 6 |
| `mynat_ind` | user-defined types | induction | 4 | no proof ≤ 10 | proved N = 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `mynat_z_or_s` | user-defined types | induction | 6 | no proof ≤ 10 | proved N = 6 | no proof ≤ 10 | proved N = 6 | proved N = 6 |
| `mynat_z_add` | user-defined types | induction+rewrite | 6 | no proof ≤ 10 | no proof ≤ 10 | timeout at N = 9 | proved N = 6 | proved N = 6 |
| `tree_ind` | user-defined types | induction | 5 | no proof ≤ 10 | proved N = 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `tree_leaf_or_node` | user-defined types | induction | 8 | no proof ≤ 10 | proved N = 8 | no proof ≤ 10 | proved N = 8 | timeout at N = 8 |
| `tree_depth` | user-defined types | induction | 5 | no proof ≤ 10 | proved N = 5 | no proof ≤ 10 | proved N = 5 | proved N = 5 |
| `pt_eta` | user-defined types | induction | 4 | no proof ≤ 10 | proved N = 4 | no proof ≤ 10 | proved N = 4 | proved N = 4 |
| `pt_cases` | user-defined types | induction | 2 | no proof ≤ 10 | proved N = 2 | no proof ≤ 10 | proved N = 2 | proved N = 2 |

Proved, by area:

| area | goals | B2_off | B2_ind | B2_rwc | B2_rwci | B2_rwcim |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| case analysis | 8 | 0 | 5 | 0 | 8 | 8 |
| generalised hypothesis | 8 | 0 | 8 | 0 | 8 | 8 |
| induction on Nat | 8 | 0 | 7 | 0 | 8 | 8 |
| lists | 8 | 0 | 5 | 1 | 5 | 5 |
| user-defined types | 8 | 0 | 7 | 0 | 8 | 7 |

Proofs against the hand count (proved runs only): the found N below, at or above the hand count.

| part | below | at | above |
| --- | ---: | ---: | ---: |
| B2_off | 0 | 0 | 0 |
| B2_ind | 0 | 32 | 0 |
| B2_rwc | 0 | 1 | 0 |
| B2_rwci | 0 | 36 | 1 |
| B2_rwcim | 0 | 35 | 1 |

## Clauses added per family (countOnly, N = 5)

Pooled over the specs of each group whose two encodings were measured (status ok in both); the setting without induction is 9b's `rwtrimcases` (iffEq, rewrite, rewriteTrim, cases), the setting with it adds `induction` (`rwtrimcasesind`).

**Group R**: 400 of 400 specs measured in both settings.

| family | without induction | with induction | added | ratio |
| --- | ---: | ---: | ---: | ---: |
| 1 node assignment | 154,118 | 191,557 | 37,439 | 1.243 |
| 2 tree shape | 168,275 | 230,710 | 62,435 | 1.371 |
| 3 context (local hypotheses, ancestors) | 92,936 | 117,042 | 24,106 | 1.259 |
| 4 matching | 25,487,810 | 33,496,823 | 8,009,013 | 1.314 |
| 5 decomposition | 1,296,885,561 | 2,609,494,581 | 1,312,609,020 | 2.012 |
| 6 links (environment copies) | 7,623,638 | 9,589,730 | 1,966,092 | 1.258 |
| 7 eigenvariables, occurs check, scope | 10,199,110 | 14,301,908 | 4,102,798 | 1.402 |
| 8 groundness | 391,393,679 | 617,425,772 | 226,032,093 | 1.578 |
| 10 symmetry breaking | 12,644 | 15,968 | 3,324 | 1.263 |
| 11 node bounds | 20,567 | 29,980 | 9,413 | 1.458 |
| 12 cases (case children, resume) | 1,584 | 62,051 | 60,467 | 39.174 |
| 13 cases (case and resume links) | 183,758 | 4,996,760 | 4,813,002 | 27.192 |
| 14 induction (re-entry, substituted slots) | 0 | 519,738 | 519,738 | – |
| **total** | 1,732,223,680 | 3,290,472,620 | 1,558,248,940 | 1.900 |

Per spec, clauses with induction over without: median 1.212, from 1.000 to 4576.000.

**Group F2**: 139 of 139 specs measured in both settings.

| family | without induction | with induction | added | ratio |
| --- | ---: | ---: | ---: | ---: |
| 1 node assignment | 56,330 | 68,001 | 11,671 | 1.207 |
| 2 tree shape | 72,643 | 91,576 | 18,933 | 1.261 |
| 3 context (local hypotheses, ancestors) | 34,899 | 42,958 | 8,059 | 1.231 |
| 4 matching | 9,922,863 | 12,196,237 | 2,273,374 | 1.229 |
| 5 decomposition | 1,176,782,709 | 1,775,166,189 | 598,383,480 | 1.508 |
| 6 links (environment copies) | 3,366,938 | 4,234,844 | 867,906 | 1.258 |
| 7 eigenvariables, occurs check, scope | 6,692,504 | 8,443,162 | 1,750,658 | 1.262 |
| 8 groundness | 248,994,017 | 336,173,889 | 87,179,872 | 1.350 |
| 10 symmetry breaking | 8,546 | 8,990 | 444 | 1.052 |
| 11 node bounds | 8,465 | 10,451 | 1,986 | 1.235 |
| 12 cases (case children, resume) | 793 | 20,950 | 20,157 | 26.419 |
| 13 cases (case and resume links) | 61,928 | 2,043,164 | 1,981,236 | 32.993 |
| 14 induction (re-entry, substituted slots) | 0 | 141,493 | 141,493 | – |
| **total** | 1,446,002,635 | 2,138,641,904 | 692,639,269 | 1.479 |

Per spec, clauses with induction over without: median 1.239, from 1.000 to 14230.000.

## Group B against 9a-5's strict_B

| comparison | runs |
| --- | ---: |
| not proved in either, same outcome, ending at a lower N | 5 |
| not proved in either, same outcome, ending at the same N | 6 |
| proved in 9a-5, now timeout | 2 |
| proved in both, at the same N | 27 |

The runs whose proof changed:

- `bench:div_mul_left`: proved at N = 6 in 9a-5, now timeout at N = 6
- `bench:div_mul_right`: proved at N = 6 in 9a-5, now timeout at N = 6

## Group R against 9a-5's strict_R

| comparison | runs |
| --- | ---: |
| not proved in either, outcome changed, ending at a lower N | 8 |
| not proved in either, same outcome, ending at a higher N | 11 |
| not proved in either, same outcome, ending at a lower N | 55 |
| not proved in either, same outcome, ending at the same N | 130 |
| proved in 9a-5, now timeout | 5 |
| proved in both, at the same N | 191 |

The runs whose proof changed:

- `main:A/Nat.add_right_comm`: proved at N = 6 in 9a-5, now timeout at N = 5
- `main:A/UInt8.lt_of_le_of_ne`: proved at N = 7 in 9a-5, now timeout at N = 7
- `main:B/Int.Internal.Linear.cooper_left_split_dvd/46`: proved at N = 10 in 9a-5, now timeout at N = 7
- `main:B/Lean.Grind.CommRing.le_norm_tight_expr/22`: proved at N = 4 in 9a-5, now timeout at N = 4
- `main:B/UInt8.lt_of_le_of_ne/0`: proved at N = 7 in 9a-5, now timeout at N = 7

## Group F2

Outcomes by tier:

| tier | goals | proved | no_proof_le_Nmax | timeout | crash |
| --- | ---: | ---: | ---: | ---: | ---: |
| A | 100 | 0 | 24 | 71 | 5 |
| B | 39 | 0 | 9 | 27 | 3 |

No goal of group F2 was proved.

