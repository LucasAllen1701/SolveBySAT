# Milestone 10, stage 10c: the final evaluation and the limits study

M10_PLAN 4 with amendment 7.3, on the milestone 10 machine (Intel Core i5-10400, 31 GiB, no swap). Written by
`eval/m10/report.py` from the data files alone. Stop rules of 4.1 (decoder failure or internal error; at an N
both answered, off SAT and defaults UNSAT, or defaults SAT and the second phase UNSAT): checked live by the
driver in every part.

## 0. The consistency check (4.1)

9a-5's `strict_B` (40 runs) rerun here at its settings and a 10 GB cap.

| outcome | 9a-5's machine | this machine |
| --- | ---: | ---: |
| proved | 29 | 32 |
| no proof | 4 | 5 |
| timeout | 7 | 3 |

- N answered on both machines with different answers: **0**.
- Speed: on the 29 goals proved on both, `total_ms` sums to 38.6 s here and 109.4 s there: a ratio of **2.83**.

## 1. Coverage (4.1)

The sample: 300 Tier A and 300 Tier B goals of milestone 7's population (`eval/m10/sample.tsv`), each with its
oracle H; N from 1 to 10; solver 20 s per call, N loop 120 s, watchdog 300 s, 24 GB. Wilson 95% intervals.

| setting | Tier A proved | 95% interval | Tier B proved | 95% interval | both tiers |
| --- | ---: | ---: | ---: | ---: | ---: |
| milestone 7, the whole population (EVAL.md) | 140 of 3,000 (4.7%) | 4.0–5.5% | 836 of 3,000 (27.9%) | 26.3–29.5% | 16.3% |
| milestone 7's records of this sample | 13 of 300 (4.3%) | 2.5–7.3% | 86 of 300 (28.7%) | 23.8–34.0% | 99 of 600 (16.5%) |
| **off** | 13 of 300 (4.3%) | 2.5–7.3% | 87 of 300 (29.0%) | 24.2–34.4% | 100 of 600 (16.7%) |
| **defaults** | 28 of 300 (9.3%) | 6.5–13.2% | 124 of 300 (41.3%) | 35.9–47.0% | 152 of 600 (25.3%) |
| **bang** | 29 of 300 (9.7%) | 6.8–13.5% | 125 of 300 (41.7%) | 36.2–47.3% | 154 of 600 (25.7%) |

- **off**: every milestone 9 option off (milestone 8's tactic).
- **defaults**: the defaults: iffEq, rewrite (eqTrans, rewriteTrim), cases.
- **bang**: solve_by_sat!: the defaults, then the second phase (rewriteMiddle, induction, its proof fields).
- Milestone 7's limits were the same; its records of this sample include its memory crashes at 2.5 GB.

### Outcomes

| outcome | tier | milestone 7 | off | defaults | bang |
| --- | --- | ---: | ---: | ---: | ---: |
| proved | A | 13 | 13 | 28 | 29 |
| proved | B | 86 | 87 | 124 | 125 |
| no proof | A | 171 | 228 | 135 | 68 |
| no proof | B | 145 | 177 | 65 | 37 |
| timeout | A | 4 | 32 | 110 | 171 |
| timeout | B | 2 | 13 | 88 | 114 |
| crash | A | 85 | 0 | 0 | 5 |
| crash | B | 44 | 0 | 0 | 1 |
| rejected | A | 27 | 27 | 27 | 27 |
| rejected | B | 23 | 23 | 23 | 23 |

Timeouts by the limit that ended them (solver: a call's 20 s; loop: the N loop's 120 s; watchdog: 300 s):

| setting | solver | loop | watchdog |
| --- | ---: | ---: | ---: |
| off | 33 | 12 | 0 |
| defaults | 173 | 25 | 0 |
| bang | 262 | 23 | 0 |

## 2. Transitions between settings (4.1)

### Milestone 7 → off

| milestone 7 ↓ / off → | proved | no proof | timeout | rejected | total |
| --- | ---: | ---: | ---: | ---: | ---: |
| proved | 99 | 0 | 0 | 0 | 99 |
| no proof | 0 | 316 | 0 | 0 | 316 |
| timeout | 0 | 2 | 4 | 0 | 6 |
| crash | 1 | 87 | 41 | 0 | 129 |
| rejected | 0 | 0 | 0 | 50 | 50 |

### off → defaults

| off ↓ / defaults → | proved | no proof | timeout | rejected | total |
| --- | ---: | ---: | ---: | ---: | ---: |
| proved | 100 | 0 | 0 | 0 | 100 |
| no proof | 51 | 200 | 154 | 0 | 405 |
| timeout | 1 | 0 | 44 | 0 | 45 |
| rejected | 0 | 0 | 0 | 50 | 50 |

Proved with off and not with the defaults: 0.
Proved by both: at a lower N with the defaults 0, at a higher N 0.

Goals with an N that off answered SAT and the defaults UNSAT (4.1's stop rule): 0.

### defaults → the second phase (the goals the defaults did not prove)

| defaults ↓ / second phase → | proved | no proof | timeout | crash | rejected | total |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| no proof | 2 | 105 | 93 | 0 | 0 | 200 |
| timeout | 0 | 0 | 192 | 6 | 0 | 198 |
| rejected | 0 | 0 | 0 | 0 | 50 | 50 |

Goals with an N that the defaults answered SAT and the second phase UNSAT (4.1's stop rule): 0.

Proved by the second phase: 2.
- `main:A/Int.lt_add_of_sub_left_lt` (Tier A): proved N = 7; defaults no proof ≤ 10; second phase 3.3 s
- `main:B/Int.neg_le_of_neg_le/1` (Tier B): proved N = 5; defaults no proof ≤ 10; second phase 0.6 s

## 3. Proved at N (4.1)

| setting | tier | N = 1 | N = 2 | N = 3 | N = 4 | N = 5 | N = 6 | N = 7 | N = 8 | N = 9 | N = 10 | median |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| milestone 7 | A | 1 | 2 | 3 | 2 | 3 | 0 | 2 | 0 | 0 | 0 | 4 |
| milestone 7 | B | 51 | 13 | 10 | 5 | 4 | 3 | 0 | 0 | 0 | 0 | 1 |
| off | A | 1 | 2 | 3 | 2 | 3 | 0 | 2 | 0 | 0 | 0 | 4 |
| off | B | 51 | 13 | 10 | 5 | 5 | 3 | 0 | 0 | 0 | 0 | 1 |
| defaults | A | 1 | 2 | 3 | 5 | 5 | 4 | 7 | 1 | 0 | 0 | 5 |
| defaults | B | 56 | 23 | 14 | 14 | 10 | 5 | 1 | 0 | 1 | 0 | 2 |
| bang | A | 1 | 2 | 3 | 5 | 5 | 4 | 8 | 1 | 0 | 0 | 5 |
| bang | B | 56 | 23 | 14 | 14 | 11 | 5 | 1 | 0 | 1 | 0 | 2 |

## 4. Certified "no proof ≤ 10" answers (4.1)

A goal whose every N from 1 to 10 was answered UNSAT (or excluded before encoding): no proof of at most 10 nodes
exists with its H and the setting's options.

| setting | Tier A | Tier B | both |
| --- | ---: | ---: | ---: |
| milestone 7 | 171 | 145 | 316 |
| off | 228 | 177 | 405 |
| defaults | 135 | 65 | 200 |
| bang | 68 | 37 | 105 |

For bang, the answer is the second phase's (with more rules than the defaults).

## 5. Time and peak memory (4.1)

Time: the run's `total_ms` (the call, from the goal to its end); for bang, the defaults' time plus the second
phase's. Memory: the larger of the Lean process's resident size at the goal's end and the solver's peak at any N
(the process's high-water mark is not per goal: a shard of 50 goals shares one process); an out-of-memory crash
counts at 24 GB. For bang, the larger of its two phases.

| setting | runs | proofs: median s | p90 s | max s | all runs: median s | p90 s | total h |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| off | 600 | 0.1 | 0.7 | 11.6 | 1.5 | 48.6 | 2.3 |
| defaults | 600 | 0.1 | 3.9 | 37.8 | 9.5 | 64.0 | 4.5 |
| bang | 600 | 0.1 | 3.9 | 37.8 | 52.6 | 154.8 | 10.7 |

| setting | memory: median GB | p90 GB | max GB | runs over 2.5 GB | over 10 GB | out-of-memory crashes |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| off | 0.9 | 2.6 | 12.0 | 68 | 2 | 0 |
| defaults | 1.1 | 4.0 | 15.2 | 108 | 6 | 0 |
| bang | 1.6 | 8.2 | 24.0 | 227 | 33 | 6 |

Largest CNF encoded per run (variables and clauses at its last N), median and max:

| setting | runs encoded | vars: median | max | clauses: median | max |
| --- | ---: | ---: | ---: | ---: | ---: |
| off | 550 | 61,520 | 17,754,048 | 586,773 | 97,452,782 |
| defaults | 550 | 246,222 | 21,724,929 | 2,579,158 | 122,669,147 |
| bang (second phase) | 392 | 1,497,121 | 19,549,533 | 13,330,551 | 130,581,564 |

## 6. Rules used, by kind (4.1)

Among the proofs of each part: how many proofs use a rule of each kind (and the uses in all). Rewriting rules
(`rules_used_by`), the eliminations of `cases`, `propext` (from `iffEq`), and the second phase's induction.

| part | proofs | subst | congr | refl | symm | trans | Or.elim | Exists.elim | False.elim | propext | induction | IH | em | byContra |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| defaults | 152 | 6 (7) | 41 (53) | 2 (2) | 6 (6) | 8 (9) | 1 (1) | 0 (0) | 1 (1) | 10 (11) | 0 (0) | 0 (0) | 0 (0) | 0 (0) |
| bang (second phase) | 2 | 2 (3) | 0 (0) | 0 (0) | 2 (2) | 0 (0) | 0 (0) | 0 (0) | 0 (0) | 0 (0) | 0 (0) | 0 (0) | 0 (0) | 0 (0) |
| L1 | 9 | 4 (6) | 3 (4) | 0 (0) | 0 (0) | 0 (0) | 4 (5) | 2 (3) | 0 (0) | 0 (0) | 3 (3) | 2 (2) | 2 (2) | 1 (1) |
| L2 | 6 | 1 (1) | 6 (15) | 0 (0) | 2 (2) | 2 (3) | 0 (0) | 0 (0) | 0 (0) | 1 (2) | 0 (0) | 0 (0) | 0 (0) | 0 (0) |

Proofs of the defaults that use none of these: 99 of 152.

## 7. The limits study (4.2)

Solver 300 s per call, N loop 1,800 s, watchdog 3,600 s, 24 GB, N from 1 to 12; each goal in its stage's
setting. Stage: the goal's record in its stage (L1: 9b's `B_all` with 9b-m's memory reruns, 9c's `B2_rwci`,
9b-2's `B4_rwcbcci`; L2: 9a-5's `strict_R`), at 20 s, 120 s, N ≤ 10. Time: `total_ms`, the call from the goal to
its end. Largest call: the longest single solver call. Peak: the run's slice (`peaks.jsonl`).

### L1 (benchmark goals not proved with every useful option)

Outcomes: proved 9, no proof 4, timeout 2 (of 15).

| goal | stage | now | time s | largest call s | peak GB |
| --- | --- | --- | ---: | ---: | ---: |
| `bench2:list_append_nil` | timeout (solver) at N = 5 | proved N = 6 | 204.5 | 105.5 | 9.7 |
| `bench2:list_mem_append_right` | timeout (loop) at N = 6 | proved N = 8 | 362.8 | 172.4 | 18.1 |
| `bench2:list_nil_or_cons` | timeout (solver) at N = 7 | proved N = 7 | 40.4 | 11.8 | 4.2 |
| `bench4:mixed_split_exists` | timeout (solver) at N = 8 | proved N = 9 | 27.3 | 9.5 | 1.0 |
| `bench4:mixed_split_rewrite` | timeout (solver) at N = 7 | proved N = 8 | 33.3 | 16.5 | 0.6 |
| `bench4:split_eq_trichotomy` | timeout (solver) at N = 6 | proved N = 7 | 71.0 | 15.9 | 8.3 |
| `bench:div_add` | timeout (solver) at N = 8 | proved N = 10 | 217.9 | 151.5 | 1.2 |
| `bench:div_mul_of_or` | timeout (solver) at N = 7 | timeout (solver) at N = 9 | 671.4 | 300.1 | 1.3 |
| `bench:list_forall_mem_cons` | timeout (solver) at N = 10 | no proof ≤ 12 | 119.3 | 14.8 | 10.6 |
| `bench:list_mem_append_comm` | timeout (solver) at N = 7 | proved N = 7 | 58.1 | 16.1 | 6.6 |
| `bench:list_mem_map_of_forall` | no proof ≤ 10 | no proof ≤ 12 | 7.0 | 0.8 | 0.8 |
| `bench:list_mem_singleton` | no proof ≤ 10 | no proof ≤ 12 | 0.8 | 0.0 | 0.1 |
| `bench:order_ge_or_lt_of_le` | no proof ≤ 10 | no proof ≤ 12 | 2.5 | 0.3 | 0.2 |
| `bench:parity_even_add` | timeout (solver) at N = 7 | timeout (solver) at N = 9 | 474.8 | 300.8 | 1.0 |
| `bench:set_union_inter_distrib` | no proof ≤ 10 | proved N = 11 | 29.7 | 5.0 | 1.9 |

### L2 (9a-5's strict_R goals that ended at a limit)

Outcomes: proved 6, no proof 10, timeout 29, crash 5 (of 50).

| goal | stage | now | time s | largest call s | peak GB |
| --- | --- | --- | ---: | ---: | ---: |
| `main:A/Array.iter_equiv_iter_toList` | timeout (loop) at N = 9 | no proof ≤ 12 | 256.2 | 107.2 | 13.2 |
| `main:A/BitVec.DivModState.umod_eq_of_lawful` | timeout (solver) at N = 9 | no proof ≤ 12 | 255.9 | 82.5 | 9.1 |
| `main:A/ISize.ofNat_mul` | timeout (solver) at N = 9 | timeout (solver) at N = 12 | 429.8 | 300.0 | 1.6 |
| `main:A/Int16.or_not_self` | timeout (solver) at N = 6 | timeout (solver) at N = 8 | 439.8 | 300.2 | 6.0 |
| `main:A/Int16.toInt_ofInt` | timeout (solver) at N = 8 | timeout (solver) at N = 12 | 625.6 | 300.8 | 1.5 |
| `main:A/Nat.toArray_roc_eq_singleton_iff` | timeout (solver) at N = 8 | no proof ≤ 12 | 209.3 | 33.4 | 17.3 |
| `main:A/Std.DHashMap.Internal.Raw₀.Const.get!_eq_default` | timeout (solver) at N = 7 | timeout (solver) at N = 11 | 795.4 | 303.5 | 24.0 |
| `main:A/Std.DHashMap.Raw.Const.get?_emptyWithCapacity` | timeout (solver) at N = 6 | timeout (solver) at N = 8 | 471.2 | 302.8 | 16.5 |
| `main:A/Std.DTreeMap.Internal.Impl.Const.get!_insert!_self` | timeout (solver) at N = 6 | crash (oom) at N = 9 | 472.4 | – | 24.0 |
| `main:A/Std.DTreeMap.Raw.contains_eq_false_iff_not_mem` | timeout (loop) at N = 10 | no proof ≤ 12 | 110.2 | 11.8 | 8.8 |
| `main:A/Std.Internal.List.Const.getValue?_modifyKey_self` | timeout (solver) at N = 7 | timeout (solver) at N = 10 | 671.2 | 303.5 | 17.2 |
| `main:A/Std.Internal.List.getKey?_insertEntry_self` | timeout (solver) at N = 9 | timeout (solver) at N = 12 | 570.1 | 300.7 | 7.3 |
| `main:A/Std.Rxi.LawfulHasSize.ofMap` | timeout (solver) at N = 5 | crash (oom) at N = 8 | 243.8 | – | 24.0 |
| `main:A/String.revSkip?_toSlice` | timeout (solver) at N = 5 | crash (oom) at N = 8 | 396.1 | – | 24.0 |
| `main:A/UInt16.lt_add_one` | timeout (solver) at N = 8 | timeout (solver) at N = 11 | 710.2 | 302.2 | 4.7 |
| `main:A/UInt16.sub_mul` | timeout (solver) at N = 6 | proved N = 9 | 108.1 | 55.7 | 1.4 |
| `main:A/UInt8.add_eq_left` | timeout (solver) at N = 6 | crash (oom) at N = 11 | 910.6 | – | 24.0 |
| `main:A/USize.toUInt64_shiftLeft_of_lt` | timeout (solver) at N = 7 | timeout (solver) at N = 10 | 603.1 | 300.2 | 3.4 |
| `main:A/Vector.getElem?_setIfInBounds_ne` | timeout (solver) at N = 4 | timeout (solver) at N = 7 | 625.3 | 301.5 | 14.4 |
| `main:A/Vector.mem_singleton` | timeout (loop) at N = 6 | crash (oom) at N = 9 | 297.4 | – | 24.0 |
| `main:B/Array.eq_iff_flatten_eq/49` | timeout (loop) at N = 7 | timeout (solver) at N = 10 | 842.3 | 308.0 | 15.1 |
| `main:B/BitVec.neg_mul_neg/1` | timeout (loop) at N = 5 | timeout (solver) at N = 7 | 611.2 | 303.5 | 22.5 |
| `main:B/BitVec.not_lt/4` | timeout (solver) at N = 7 | timeout (solver) at N = 11 | 686.0 | 300.1 | 2.6 |
| `main:B/Int.lcm_eq_natAbs_left_iff_dvd/3` | timeout (solver) at N = 7 | timeout (solver) at N = 10 | 589.7 | 300.0 | 1.4 |
| `main:B/Int.mem_toNat?/1` | timeout (solver) at N = 9 | no proof ≤ 12 | 285.3 | 124.1 | 9.9 |
| `main:B/Int.sign_pos_iff/9` | timeout (solver) at N = 9 | no proof ≤ 12 | 387.1 | 293.3 | 0.6 |
| `main:B/Int.zero_lcm/1` | timeout (solver) at N = 8 | timeout (solver) at N = 10 | 370.5 | 300.0 | 0.9 |
| `main:B/Int32.xor_right_inj/1` | timeout (solver) at N = 5 | timeout (solver) at N = 7 | 482.4 | 300.8 | 13.8 |
| `main:B/Int8.lt_of_le_of_ne/2` | timeout (solver) at N = 6 | timeout (solver) at N = 9 | 658.5 | 300.5 | 7.5 |
| `main:B/Int8.not_inj/3` | timeout (solver) at N = 5 | timeout (solver) at N = 8 | 714.0 | 300.8 | 6.9 |
| `main:B/Int8.toInt32_ne_minValue/12` | timeout (solver) at N = 10 | no proof ≤ 12 | 348.8 | 296.0 | 0.5 |
| `main:B/Lean.Grind.CommRing.Stepwise.d_step1C/0` | timeout (loop) at N = 6 | timeout (solver) at N = 8 | 634.4 | 310.9 | 17.2 |
| `main:B/Lean.Grind.Linarith.zero_ne_one_of_field/11` | timeout (solver) at N = 6 | timeout (solver) at N = 11 | 696.0 | 300.2 | 4.1 |
| `main:B/Lean.Sym.String.lt_eq_true/1` | timeout (solver) at N = 8 | proved N = 10 | 168.2 | 126.5 | 0.8 |
| `main:B/Nat.add_max_add_right/11` | timeout (solver) at N = 10 | no proof ≤ 12 | 135.2 | 50.4 | 2.5 |
| `main:B/Nat.getElem!_toArray_ric/1` | timeout (solver) at N = 7 | timeout (solver) at N = 10 | 530.9 | 300.1 | 2.9 |
| `main:B/Option.choice_eq_some/9` | timeout (solver) at N = 7 | no proof ≤ 12 | 631.8 | 235.9 | 2.5 |
| `main:B/Std.DHashMap.Internal.Raw₀.Const.size_alter/26` | timeout (solver) at N = 6 | timeout (solver) at N = 10 | 624.0 | 300.0 | 3.8 |
| `main:B/Std.DHashMap.Raw.Const.mem_iff_isSome_get?/13` | timeout (solver) at N = 5 | proved N = 8 | 487.6 | 189.2 | 10.4 |
| `main:B/Std.DTreeMap.Internal.Impl.getKey?_inter_of_contains_eq_false_left/4` | timeout (solver) at N = 8 | timeout (solver) at N = 9 | 344.3 | 300.0 | 0.6 |
| `main:B/Std.DTreeMap.getKey?_diff_of_not_mem_right/0` | timeout (solver) at N = 5 | timeout (solver) at N = 10 | 839.8 | 304.2 | 9.0 |
| `main:B/Std.Do.WP.pure/6` | timeout (solver) at N = 6 | timeout (solver) at N = 9 | 620.9 | 300.3 | 11.0 |
| `main:B/String.Slice.Pattern.Model.Char.instNoSuffixPatternModelChar/12` | timeout (solver) at N = 8 | proved N = 9 | 43.2 | 19.5 | 0.8 |
| `main:B/String.Slice.Pattern.Model.Char.isLongestRevMatchAtChain_iff/10` | timeout (solver) at N = 5 | timeout (solver) at N = 8 | 533.2 | 300.5 | 6.2 |
| `main:B/String.Slice.Pattern.Model.isLongestRevMatch_iff_isLongestRevMatchAt_ofSliceTo/1` | timeout (solver) at N = 6 | proved N = 9 | 430.8 | 258.6 | 4.4 |
| `main:B/UInt16.add_eq_left/1` | timeout (solver) at N = 5 | timeout (solver) at N = 7 | 412.0 | 301.3 | 8.0 |
| `main:B/UInt16.lt_iff_le_and_ne/0` | timeout (loop) at N = 10 | no proof ≤ 12 | 228.9 | 83.5 | 10.8 |
| `main:B/UInt64.lt_add_one/5` | timeout (solver) at N = 8 | timeout (solver) at N = 12 | 561.0 | 300.1 | 2.1 |
| `main:B/UInt64.toUInt8_le/7` | timeout (solver) at N = 9 | timeout (solver) at N = 11 | 517.4 | 300.0 | 0.4 |
| `main:B/UInt8.toUInt64_sub/3` | timeout (solver) at N = 7 | proved N = 10 | 197.6 | 93.2 | 1.3 |

### Which limits were only impatience

A stage limit (a timeout, or a memory crash) was only impatience if, with the longer limits, the goal is proved
at an N ≤ 10 (the stage's range) or answered "no proof" for every N ≤ 10 it had not reached.

| group | stage outcome | proved, N ≤ 10 | proved, N = 11 or 12 | no proof ≤ 12 | still a timeout | crash | goals |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| L1 | timeout | 8 | 0 | 1 | 2 | 0 | 11 |
| L1 | no proof | 0 | 1 | 3 | 0 | 0 | 4 |
| L2 | timeout | 6 | 0 | 10 | 29 (9 with no proof ≤ 10) | 5 | 50 |

- Of the 61 goals that ended at a limit in their stage, **34** limits were only impatience: 14 proved at N ≤ 10, 20 answered "no proof" for every N ≤ 10. 0 more are proved at N = 11 or 12. 22 still end at a time limit before answering every N ≤ 10, and 5 at the memory cap.

### What time limit would have proved what share

The time to proof of every proof of the study (the whole call, as `timeout` limits it), against a limit:

| group | proofs | ≤ 30 s | ≤ 60 s | ≤ 120 s | ≤ 300 s | longest |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| L1 | 9 | 2 (22.2%) | 5 (55.6%) | 6 (66.7%) | 8 (88.9%) | 362.8 |
| L2 | 6 | 0 (0.0%) | 1 (16.7%) | 2 (33.3%) | 4 (66.7%) | 487.6 |
| both | 15 | 2 (13.3%) | 6 (40.0%) | 8 (53.3%) | 12 (80.0%) | 487.6 |

With the final evaluation's proofs, at its limits (the setting's proofs within each time):

| setting | proofs | ≤ 30 s | ≤ 60 s | ≤ 120 s | ≤ 300 s |
| --- | ---: | ---: | ---: | ---: | ---: |
| off | 100 | 100 (100.0%) | 100 (100.0%) | 100 (100.0%) | 100 (100.0%) |
| defaults | 152 | 149 (98.0%) | 152 (100.0%) | 152 (100.0%) | 152 (100.0%) |
| bang | 154 | 151 (98.1%) | 154 (100.0%) | 154 (100.0%) | 154 (100.0%) |

The time of each study proof, in order:

| goal | group | N | time s | largest call s | stage |
| --- | --- | ---: | ---: | ---: | --- |
| `bench4:mixed_split_exists` | L1 | 9 | 27.3 | 9.5 | timeout (solver) at N = 8 |
| `bench:set_union_inter_distrib` | L1 | 11 | 29.7 | 5.0 | no proof ≤ 10 |
| `bench4:mixed_split_rewrite` | L1 | 8 | 33.3 | 16.5 | timeout (solver) at N = 7 |
| `bench2:list_nil_or_cons` | L1 | 7 | 40.4 | 11.8 | timeout (solver) at N = 7 |
| `main:B/String.Slice.Pattern.Model.Char.instNoSuffixPatternModelChar/12` | L2 | 9 | 43.2 | 19.5 | timeout (solver) at N = 8 |
| `bench:list_mem_append_comm` | L1 | 7 | 58.1 | 16.1 | timeout (solver) at N = 7 |
| `bench4:split_eq_trichotomy` | L1 | 7 | 71.0 | 15.9 | timeout (solver) at N = 6 |
| `main:A/UInt16.sub_mul` | L2 | 9 | 108.1 | 55.7 | timeout (solver) at N = 6 |
| `main:B/Lean.Sym.String.lt_eq_true/1` | L2 | 10 | 168.2 | 126.5 | timeout (solver) at N = 8 |
| `main:B/UInt8.toUInt64_sub/3` | L2 | 10 | 197.6 | 93.2 | timeout (solver) at N = 7 |
| `bench2:list_append_nil` | L1 | 6 | 204.5 | 105.5 | timeout (solver) at N = 5 |
| `bench:div_add` | L1 | 10 | 217.9 | 151.5 | timeout (solver) at N = 8 |
| `bench2:list_mem_append_right` | L1 | 8 | 362.8 | 172.4 | timeout (loop) at N = 6 |
| `main:B/String.Slice.Pattern.Model.isLongestRevMatch_iff_isLongestRevMatchAt_ofSliceTo/1` | L2 | 9 | 430.8 | 258.6 | timeout (solver) at N = 6 |
| `main:B/Std.DHashMap.Raw.Const.mem_iff_isSome_get?/13` | L2 | 8 | 487.6 | 189.2 | timeout (solver) at N = 5 |

