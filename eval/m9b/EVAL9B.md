# 9b: family 1, the motive is the current goal (M9_PLAN 5.4)

Written by `eval/m9b/report.py` from the data files of `eval/m9b/` and 9a-4's `eval/m9a4/runs/results.jsonl`. The design, the argument and its two fixes (amendment 6.5) are in NOTES.md ("9b: family 1").

## The groups

- **Group B**: the benchmark `Test/MathBench.lean`, 40 goals, in four settings.
- **Group F**: main-run goals accepted by the compiler and not proved in milestone 7, whose E5 obstacles all lie in families 3A and 1 with at least one in family 1 (E5's own code, `m7-data` `eval/report.py`). Population: Tier A 43, Tier B 6 (family 1 alone: 4); all of them are run, in the setting cases, iffEq, rewrite.
- **Group R**: 9a-4's 400 specs, in 9a-4's settings with cases.
- Limits: milestone 7's, node bounds and exclusive pairs on, `rewriteTrim` at its default, N from 1 to 10.
- Stops: 0.

## Outcomes per group and setting

| run | setting | runs | proved | no_proof_le_Nmax | timeout | crash |
| --- | --- | --- | --- | --- | --- | --- |
| B_off | every milestone 9 option off | 40 | 7 | 32 | 0 | 1 |
| B_cases | cases | 40 | 24 | 14 | 0 | 2 |
| B_rw | iffEq, rewrite | 40 | 9 | 21 | 6 | 4 |
| B_all | cases, iffEq, rewrite | 40 | 30 | 4 | 3 | 3 |
| F | cases, iffEq, rewrite | 49 | 2 | 21 | 10 | 16 |
| R | 9a-4's (iffEq, rewrite, rewriteTrim) with cases | 400 | 198 | 32 | 79 | 91 |

## Proved at N

| run | N = 1 | N = 2 | N = 3 | N = 4 | N = 5 | N = 6 | N = 7 | N = 8 | N = 9 | N = 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| B_off | 0 | 0 | 5 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| B_cases | 0 | 0 | 9 | 2 | 5 | 3 | 0 | 1 | 4 | 0 |
| B_rw | 0 | 0 | 7 | 1 | 1 | 0 | 0 | 0 | 0 | 0 |
| B_all | 0 | 0 | 11 | 2 | 5 | 6 | 1 | 0 | 5 | 0 |
| F | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 | 0 |
| R | 53 | 42 | 33 | 28 | 19 | 12 | 6 | 2 | 2 | 1 |

## Rules used by the proofs, by kind

Nodes of the decoded proofs, summed over the proved runs; "proofs with" counts the proofs that use at least one. Nesting is the largest number of elimination nodes on one branch of a proof.

| run | proved | Or.elim | Exists.elim | False.elim | proofs with an elimination | nesting 2 or more | subst | congr | refl | symm | trans | proofs with a generated rule | propext nodes |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| B_off | 7 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B_cases | 24 | 13 | 4 | 7 | 17 | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| B_rw | 9 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 0 | 2 | 0 |
| B_all | 30 | 13 | 9 | 7 | 21 | 5 | 3 | 4 | 0 | 1 | 5 | 7 | 0 |
| F | 2 | 2 | 0 | 1 | 2 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| R | 198 | 0 | 0 | 1 | 1 | 0 | 19 | 98 | 3 | 6 | 11 | 85 | 19 |

## The benchmark, goal by goal

Label: what the ordinary proof in `Test/MathBench.lean` needs beyond SPEC 2.2's class (written before any 9b code).

| goal | area | label | B_off | B_cases | B_rw | B_all |
| --- | --- | --- | --- | --- | --- | --- |
| `logic_or_comm` | logic | cases | no proof ≤ 10 | proved N = 5 | no proof ≤ 10 | proved N = 5 |
| `logic_and_or_distrib` | logic | cases | no proof ≤ 10 | proved N = 9 | no proof ≤ 10 | proved N = 9 |
| `logic_disj_syllogism` | logic | cases | no proof ≤ 10 | proved N = 5 | no proof ≤ 10 | proved N = 5 |
| `logic_ex_falso` | logic | cases | no proof ≤ 10 | proved N = 3 | no proof ≤ 10 | proved N = 3 |
| `logic_contrapositive` | logic | neither | proved N = 3 | proved N = 3 | proved N = 3 | proved N = 3 |
| `logic_exists_and` | logic | cases | no proof ≤ 10 | proved N = 6 | no proof ≤ 10 | proved N = 6 |
| `logic_exists_forall` | logic | cases | no proof ≤ 10 | proved N = 3 | no proof ≤ 10 | proved N = 3 |
| `logic_not_exists` | logic | cases | no proof ≤ 10 | proved N = 3 | no proof ≤ 10 | proved N = 3 |
| `order_le_or_lt` | orders | cases | no proof ≤ 10 | proved N = 5 | no proof ≤ 10 | proved N = 5 |
| `order_ne_lt_or_gt` | orders | cases | no proof ≤ 10 | proved N = 9 | no proof ≤ 10 | proved N = 9 |
| `order_le_of_eq_or_eq` | orders | both | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 | proved N = 7 |
| `order_le_of_eq_of_le` | orders | rewrite | no proof ≤ 10 | no proof ≤ 10 | proved N = 3 | proved N = 3 |
| `order_not_le_of_lt` | orders | neither | proved N = 4 | proved N = 4 | proved N = 4 | proved N = 4 |
| `order_upper_bound` | orders | cases | no proof ≤ 10 | proved N = 9 | no proof ≤ 10 | proved N = 9 |
| `order_eq_of_not_lt` | orders | cases | no proof ≤ 10 | proved N = 9 | no proof ≤ 10 | proved N = 9 |
| `order_ge_or_lt_of_le` | orders | both | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 |
| `div_trans` | divisibility | both | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 | proved N = 9 |
| `div_refl` | divisibility | rewrite | no proof ≤ 10 | no proof ≤ 10 | proved N = 3 | proved N = 3 |
| `div_add` | divisibility | both | no proof ≤ 10 | no proof ≤ 10 | timeout at N = 9 | timeout at N = 8 |
| `div_mul_right` | divisibility | both | no proof ≤ 10 | no proof ≤ 10 | timeout at N = 8 | proved N = 6 |
| `div_mul_left` | divisibility | both | no proof ≤ 10 | no proof ≤ 10 | timeout at N = 8 | proved N = 6 |
| `div_mul_of_or` | divisibility | both | no proof ≤ 10 | no proof ≤ 10 | timeout at N = 7 | timeout at N = 7 |
| `parity_even_add` | divisibility | both | no proof ≤ 10 | no proof ≤ 10 | timeout at N = 8 | timeout at N = 7 |
| `parity_even_mul` | divisibility | both | no proof ≤ 10 | no proof ≤ 10 | timeout at N = 8 | proved N = 6 |
| `set_subset_trans` | sets | neither | proved N = 3 | proved N = 3 | proved N = 3 | proved N = 3 |
| `set_union_subset` | sets | cases | no proof ≤ 10 | proved N = 5 | no proof ≤ 10 | proved N = 5 |
| `set_subset_inter` | sets | neither | proved N = 5 | proved N = 5 | proved N = 5 | proved N = 5 |
| `set_union_mono` | sets | cases | no proof ≤ 10 | proved N = 6 | no proof ≤ 10 | proved N = 6 |
| `set_union_inter_distrib` | sets | cases | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 |
| `set_compl_subset` | sets | neither | proved N = 3 | proved N = 3 | proved N = 3 | proved N = 3 |
| `set_empty_subset` | sets | cases | no proof ≤ 10 | proved N = 3 | no proof ≤ 10 | proved N = 3 |
| `set_nonempty_mono` | sets | cases | no proof ≤ 10 | proved N = 4 | no proof ≤ 10 | proved N = 4 |
| `list_mem_append_left` | lists | neither | proved N = 3 | proved N = 3 | proved N = 3 | proved N = 3 |
| `list_mem_append_comm` | lists | cases | crash (oom) at N = 7 | crash (oom) at N = 6 | crash (oom) at N = 7 | crash (oom) at N = 6 |
| `list_mem_of_mem_cons_of_ne` | lists | cases | no proof ≤ 10 | proved N = 6 | crash (oom) at N = 9 | proved N = 6 |
| `list_cons_subset_cons` | lists | cases | no proof ≤ 10 | proved N = 8 | crash (oom) at N = 8 | crash (oom) at N = 7 |
| `list_mem_reverse_append` | lists | neither | proved N = 3 | proved N = 3 | proved N = 3 | proved N = 3 |
| `list_mem_map_of_forall` | lists | cases | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 |
| `list_forall_mem_cons` | lists | both | no proof ≤ 10 | crash (oom) at N = 10 | crash (oom) at N = 9 | crash (oom) at N = 8 |
| `list_mem_singleton` | lists | rewrite | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 | no proof ≤ 10 |

Proved, by label:

| label | goals | B_off | B_cases | B_rw | B_all |
| --- | --- | --- | --- | --- | --- |
| neither | 7 | 7 | 7 | 7 | 7 |
| cases | 20 | 0 | 17 | 0 | 16 |
| rewrite | 3 | 0 | 0 | 2 | 2 |
| both | 10 | 0 | 0 | 0 | 5 |

## Clauses added per family (countOnly, N = 5)

Pooled over the specs of each group whose two encodings were measured (status ok in both); the setting without cases is 9a-4's (`rwtrim`), the setting with cases adds `cases` (`rwtrimcases`).

**Group F**: 49 specs measured in both settings (0 not: a status other than ok in one).

| family | without cases | with cases | added | ratio |
| --- | --- | --- | --- | --- |
| 1 node assignment | 18,349 | 22,746 | 4,397 | 1.240 |
| 2 tree shape | 16,638 | 21,385 | 4,747 | 1.285 |
| 3 context (local hypotheses, ancestors) | 11,684 | 14,729 | 3,045 | 1.261 |
| 4 matching | 2,984,617 | 3,577,618 | 593,001 | 1.199 |
| 5 decomposition | 102,146,398 | 188,972,793 | 86,826,395 | 1.850 |
| 6 links (environment copies) | 832,332 | 1,051,388 | 219,056 | 1.263 |
| 7 eigenvariables, occurs check, scope | 1,064,434 | 1,242,330 | 177,896 | 1.167 |
| 8 groundness | 59,400,938 | 70,882,662 | 11,481,724 | 1.193 |
| 10 symmetry breaking | 1,032 | 1,152 | 120 | 1.116 |
| 11 node bounds | 4,004 | 4,432 | 428 | 1.107 |
| 12 cases (case children, resume) | 0 | 3,990 | 3,990 | – |
| 13 cases (case and resume links) | 0 | 301,828 | 301,828 | – |
| **total** | 166,480,426 | 266,097,053 | 99,616,627 | 1.598 |

Per spec, clauses with cases over without: median 1.074, from 1.000 to 48715.000.

**Group R**: 400 specs measured in both settings (0 not: a status other than ok in one).

| family | without cases | with cases | added | ratio |
| --- | --- | --- | --- | --- |
| 1 node assignment | 150,024 | 154,118 | 4,094 | 1.027 |
| 2 tree shape | 163,251 | 168,275 | 5,024 | 1.031 |
| 3 context (local hypotheses, ancestors) | 90,531 | 92,936 | 2,405 | 1.027 |
| 4 matching | 24,834,325 | 25,487,810 | 653,485 | 1.026 |
| 5 decomposition | 1,195,980,388 | 1,296,885,561 | 100,905,173 | 1.084 |
| 6 links (environment copies) | 7,386,946 | 7,623,638 | 236,692 | 1.032 |
| 7 eigenvariables, occurs check, scope | 10,057,121 | 10,199,110 | 141,989 | 1.014 |
| 8 groundness | 379,749,594 | 391,393,679 | 11,644,085 | 1.031 |
| 10 symmetry breaking | 12,422 | 12,644 | 222 | 1.018 |
| 11 node bounds | 16,971 | 20,567 | 3,596 | 1.212 |
| 12 cases (case children, resume) | 0 | 1,584 | 1,584 | – |
| 13 cases (case and resume links) | 0 | 183,758 | 183,758 | – |
| **total** | 1,618,441,573 | 1,732,223,680 | 113,782,107 | 1.070 |

Per spec, clauses with cases over without: median 1.000, from 1.000 to 431005.000.

## Group R against 9a-4

| comparison | runs |
| --- | --- |
| not proved in either, outcome changed, ending at a higher N | 10 |
| not proved in either, outcome changed, ending at a lower N | 2 |
| not proved in either, outcome changed, ending at the same N | 6 |
| not proved in either, same outcome, ending at a higher N | 33 |
| not proved in either, same outcome, ending at a lower N | 2 |
| not proved in either, same outcome, ending at the same N | 149 |
| proved in both, at the same N | 194 |
| proved now, not in 9a-4 | 4 |

The runs whose proof changed:

- `main:A/Std.TreeSet.max?_eq_back?_toArray`: timeout at N = 7 in 9a-4, proved at N = 7 now
- `main:A/UInt64.toUSize_sub`: timeout at N = 9 in 9a-4, proved at N = 9 now
- `main:B/UInt32.toUInt16_sub/0`: timeout at N = 9 in 9a-4, proved at N = 9 now
- `main:B/_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.isUTF8ContinuationByte_of_assemble₃_eq_some_right/22`: timeout at N = 9 in 9a-4, proved at N = 2 now

## Group F

| goal | tier | E5 families | milestone 7 | now |
| --- | --- | --- | --- | --- |
| `A/USize.toUInt64_ofNatClamp_of_le` | A | 1, 3A | no proof ≤ 10 | timeout at N = 9 |
| `A/Nat.dvd_of_mul_dvd_mul_left` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/ISize.toInt_toInt64` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/UInt64.toNat_mod_lt` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/Int.lcm_eq_one_iff` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/Int.natAbs_eq_natAbs_iff` | A | 1, 3A | no proof ≤ 10 | crash (oom) at N = 9 |
| `A/BitVec.getElem_fill` | A | 1, 3A | crash (oom) at N = 10 | crash (oom) at N = 9 |
| `A/Nat.toList_rco_append_toList_rco` | A | 1, 3A | no proof ≤ 10 | timeout at N = 8 |
| `A/System.Platform.eight_le_numBits` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/List.IsInfix.sublist` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/Int.ne_iff_lt_or_gt` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/Std.Iterators.Types.Flatten.ext_iff` | A | 1, 3A | crash (oom) at N = 4 | crash (oom) at N = 4 |
| `A/Nat.lcm_div` | A | 1, 3A | timeout at N = 6 | timeout at N = 6 |
| `A/Int.zero_dvd` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/Int.ediv_le_ediv_iff_of_dvd_of_pos_of_pos` | A | 1, 3A | crash (oom) at N = 8 | crash (oom) at N = 8 |
| `A/Nat.gcd_div` | A | 1, 3A | timeout at N = 9 | timeout at N = 7 |
| `A/List.IsSuffix.filterMap` | A | 1, 3A | crash (oom) at N = 10 | crash (oom) at N = 5 |
| `A/Nat.gcd_sub_left_left_of_dvd` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/List.Sublist.middle` | A | 1, 3A | crash (oom) at N = 2 | crash (oom) at N = 3 |
| `A/Int64.toInt_toISize` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/_private.Init.Data.Range.Polymorphic.SInt.0.ISize.toBitVec_maxValueSealed_eq_intMaxSealed` | A | 1, 3A | no proof ≤ 10 | timeout at N = 9 |
| `A/UInt64.toUSize_le` | A | 1, 3A | no proof ≤ 10 | crash (oom) at N = 10 |
| `A/_private.Init.Data.BitVec.Lemmas.0.BitVec.or_eq_add_of_lt_of_dvd` | A | 1, 3A | no proof ≤ 10 | timeout at N = 10 |
| `A/Prod.ext_iff` | A | 1, 3A | crash (oom) at N = 9 | crash (oom) at N = 6 |
| `A/String.eq_singleton_append` | A | 1, 3A | crash (oom) at N = 7 | crash (oom) at N = 5 |
| `A/Int.ediv_nonneg_of_nonneg_of_nonneg` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/Int.ediv_le_iff_of_dvd_of_pos` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/Lean.Grind.Ring.intCast_mul_comm` | A | 1, 3A | crash (oom) at N = 10 | timeout at N = 4 |
| `A/Lean.Grind.Field.intCast_div_of_dvd` | A | 1, 3A | crash (oom) at N = 6 | crash (oom) at N = 4 |
| `A/Int.natAbs_dvd_natAbs` | A | 1, 3A | no proof ≤ 10 | crash (oom) at N = 9 |
| `A/Int.emod_pos_of_not_dvd` | A | 1, 3A | no proof ≤ 10 | timeout at N = 9 |
| `A/Or.elim` | A | 1 | no proof ≤ 10 | proved N = 5 |
| `A/USize.size_le_uint64Size` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/Int.lt_ediv_iff_of_dvd_of_pos` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/exists_prop'` | A | 1 | no proof ≤ 10 | no proof ≤ 10 |
| `A/Or.resolve_left` | A | 1 | no proof ≤ 10 | proved N = 5 |
| `A/Lean.Grind.Linarith.zero_ne_one_of_field` | A | 1, 3A | crash (oom) at N = 7 | crash (oom) at N = 7 |
| `A/Nat.exists_coprime` | A | 1, 3A | crash (oom) at N = 7 | crash (oom) at N = 9 |
| `A/Nat.le_lcm_left` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `A/List.getElem?_of_mem` | A | 1, 3A | crash (oom) at N = 7 | crash (oom) at N = 7 |
| `A/Int.coe_lcm_dvd_iff` | A | 1 | no proof ≤ 10 | no proof ≤ 10 |
| `A/List.gt_of_range'_eq_append_cons` | A | 1, 3A | crash (oom) at N = 5 | crash (oom) at N = 6 |
| `A/ISize.toNat_toBitVec_ofNat_of_lt` | A | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `B/Nat.toList_rco_append_toList_rco/0` | B | 1, 3A | no proof ≤ 10 | timeout at N = 8 |
| `B/Int.ediv_le_ediv_iff_of_dvd_of_pos_of_pos/0` | B | 1, 3A | crash (oom) at N = 9 | crash (oom) at N = 8 |
| `B/Nat.toList_rco_append_toList_rco/3` | B | 1, 3A | no proof ≤ 10 | timeout at N = 8 |
| `B/List.IsInfix.sublist/0` | B | 1, 3A | crash (oom) at N = 10 | no proof ≤ 10 |
| `B/Option.apply_get/2` | B | 1, 3A | no proof ≤ 10 | no proof ≤ 10 |
| `B/Vector.snd_lt_add_of_mem_zipIdx/3` | B | 1, 3A | crash (oom) at N = 8 | no proof ≤ 10 |

