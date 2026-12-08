# 9b-m: the new machine, the memory reruns and the liberal variant (M9_PLAN 6.6)

Written by `eval/m9bm/report.py` from the data files alone. Every run uses milestone 7's limits (solver 20 s per call, N loop 120 s, watchdog 300 s, P = 1, N from 1 to 10) and 9b's flags for its setting; the cap is 2.5 GB for the calibration and 10 GB for the rest. 9b's results are not replaced: the reruns are reported beside them.

## 1. The machine

- CPU: Intel(R) Core(TM) i7-3930K CPU @ 3.20GHz, 6 cores, 12 threads.
- Memory: 15,931 MiB; swap 2,047 MiB (off for every run: `MemorySwapMax=0`).
- Arch Linux, kernel 7.3.6-arch1-1; `vm.overcommit_memory` = 1.
- The full suite at the start: exit status 0 (292 min (17533 s)).

## 2. Calibration (2.5 GB, the old limits)

| part | runs | proved in 9b | proved here | proved in both | at the same N | N answered by both | answers that differ |
| --- | --- | --- | --- | --- | --- | --- | --- |
| calib_B (group B, B_all's setting) | 40 | 30 | 29 | 29 | 29 | 211 | 0 |
| calib_R (the first 50 specs of group R) | 50 | 18 | 17 | 17 | 17 | 204 | 0 |

The stop rule of 6.6 needs 0 in the last column and the two "proved in both" columns equal.

- **Machine speed**, the median ratio of this machine's time to 9b's on the N that both answered with over 1 s (solve) or over 1,000 ms (encode), both parts together: solve 1.545 (49 N), encode 1.562 (10 N).
  - Solve ratio quartiles: 1.440, 1.545, 1.684; min 1.333, max 2.758.

Outcomes that differ (9), each at a limit unless the stop rule fired:

| part | goal | 9b | here |
| --- | --- | --- | --- |
| calib_B | bench:div_trans | proved N = 9 | timeout at N = 8 |
| calib_R | main:B/Int16.toISize_mod/3 | timeout at N = 8 | timeout at N = 7 |
| calib_R | main:B/Lean.Sym.String.lt_eq_true/1 | timeout at N = 9 | timeout at N = 8 |
| calib_R | main:B/Std.DHashMap.Const.getKey_alter_self/16 | timeout at N = 9 | timeout at N = 8 |
| calib_R | main:B/Std.DTreeMap.Internal.Impl.get!_insertMany_list_of_mem/3 | timeout at N = 9 | timeout at N = 8 |
| calib_R | main:B/Std.Internal.List.getValue?_filter_not_contains_of_contains_eq_false_right/6 | no proof ≤ 10 | timeout at N = 10 |
| calib_R | main:B/String.Slice.Pattern.Model.Char.isLongestRevMatchAtChain_iff/9 | crash (oom) at N = 6 | timeout at N = 6 |
| calib_R | main:B/String.Slice.utf8ByteSize_sliceFrom/2 | timeout at N = 7 | timeout at N = 6 |
| calib_R | main:B/UInt32.toUInt16_sub/0 | proved N = 9 | timeout at N = 9 |

## 3. The memory reruns (10 GB)

Every 9b run that ended in a crash with cause `oom` at 2.5 GB, rerun with its own spec and setting at 10 GB, one run per shard; the peak is the run slice's `memory.peak` during the run.

| 9b run | reruns | proved | no proof ≤ 10 | solver timeout | crash (oom at 10 GB) | crash (watchdog) | other | median peak MB | max peak MB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| B_off | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 7,001 | 7,001 |
| B_cases | 2 | 0 | 1 | 1 | 0 | 0 | 0 | 4,467 | 6,101 |
| B_rw | 4 | 0 | 1 | 3 | 0 | 0 | 0 | 5,384 | 6,433 |
| B_all | 3 | 1 | 0 | 2 | 0 | 0 | 0 | 6,110 | 6,173 |
| F | 16 | 0 | 3 | 12 | 1 | 0 | 0 | 4,874 | 10,000 |
| R | 91 | 2 | 1 | 83 | 5 | 0 | 0 | 5,745 | 10,000 |
| **all** | 117 | 3 | 6 | 102 | 6 | 0 | 0 | 5,745 | 10,000 |

Peak memory of the reruns, by band (MB; a run stopped by the cap peaks at about 10,000):

| band | B_off | B_cases | B_rw | B_all | F | R | all |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 0 to 2,500 | 0 | 0 | 0 | 0 | 1 | 9 | 10 |
| 2,500 to 5,000 | 0 | 1 | 2 | 0 | 7 | 35 | 45 |
| 5,000 to 7,500 | 1 | 1 | 2 | 3 | 4 | 29 | 40 |
| over 7,500 | 0 | 0 | 0 | 0 | 4 | 18 | 22 |

Where the reruns ended, against the N at which 9b's run crashed:

- at a higher N: 76
- at a lower N: 11
- at the same N: 30
  (no proof ≤ 10 counts as N = 11)

The 3 proofs:

| 9b run | goal | 9b at 2.5 GB | here at 10 GB | peak MB | time s |
| --- | --- | --- | --- | --- | --- |
| B_all | bench:list_cons_subset_cons | crash (oom) at N = 7 | proved N = 8 | 5,299 | 90.7 |
| R | main:A/Std.DTreeMap.Internal.Impl.balanced_balanceL! | crash (oom) at N = 9 | proved N = 10 | 6,047 | 109.5 |
| R | main:B/Std.ExtDTreeMap.Const.size_insertMany_list_le/5 | crash (oom) at N = 3 | proved N = 3 | 3,291 | 45.1 |

Group B, every rerun:

| 9b run | goal | 9b at 2.5 GB | here at 10 GB | peak MB |
| --- | --- | --- | --- | --- |
| B_off | bench:list_mem_append_comm | crash (oom) at N = 7 | timeout at N = 9 | 7,001 |
| B_cases | bench:list_mem_append_comm | crash (oom) at N = 6 | timeout at N = 7 | 6,101 |
| B_cases | bench:list_forall_mem_cons | crash (oom) at N = 10 | no proof ≤ 10 | 2,833 |
| B_rw | bench:list_mem_append_comm | crash (oom) at N = 7 | timeout at N = 8 | 6,051 |
| B_rw | bench:list_mem_of_mem_cons_of_ne | crash (oom) at N = 9 | no proof ≤ 10 | 4,716 |
| B_rw | bench:list_cons_subset_cons | crash (oom) at N = 8 | timeout at N = 9 | 6,433 |
| B_rw | bench:list_forall_mem_cons | crash (oom) at N = 9 | timeout at N = 9 | 3,048 |
| B_all | bench:list_mem_append_comm | crash (oom) at N = 6 | timeout at N = 7 | 6,110 |
| B_all | bench:list_cons_subset_cons | crash (oom) at N = 7 | proved N = 8 | 5,299 |
| B_all | bench:list_forall_mem_cons | crash (oom) at N = 8 | timeout at N = 10 | 6,173 |

Proved per setting, 9b at 2.5 GB and with the reruns at 10 GB in place of its crashes:

| 9b run | specs | proved, 9b | proved, with the reruns |
| --- | --- | --- | --- |
| B_off | 40 | 7 | 7 |
| B_cases | 40 | 24 | 24 |
| B_rw | 40 | 9 | 9 |
| B_all | 40 | 30 | 31 |
| F | 49 | 2 | 2 |
| R | 400 | 198 | 200 |

## 4. The liberal variant (10 GB)

Strict selection's result for a spec is 9b's, or its memory rerun's where 9b crashed at 2.5 GB. `lib_B` has B_all's setting with `rewriteLiberal`, `lib_R` group R's (9a-4's settings with cases) with it.

Strict selection's results of the runs that 9b finished come from 9b's machine, and the liberal results from this one, whose solve and encode times are about 1.55 times 9b's (section 2). Every group B spec and the first 50 of group R also have a strict result on this machine, from the calibration.

| part | selection | runs | proved | no proof ≤ 10 | solver timeout | crash (oom) | crash (watchdog) | other | proved by both | liberal at a lower N |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| lib_B | strict | 40 | 31 | 4 | 5 | 0 | 0 | 0 |  |  |
| lib_B | liberal | 40 | 30 | 2 | 7 | 1 | 0 | 0 | 28 | 0 |
| lib_R | strict | 400 | 200 | 33 | 162 | 5 | 0 | 0 |  |  |
| lib_R | liberal | 400 | 188 | 11 | 178 | 23 | 0 | 0 | 185 | 0 |

**Proved only with `rewriteLiberal`: 5.**

| part | goal | strict | liberal | rules the proof uses | by kind and row |
| --- | --- | --- | --- | --- | --- |
| lib_B | bench:list_mem_singleton | no proof ≤ 10 | proved N = 4 | `rw.app:P#1.subst.0@root#0` | subst root 1 |
| lib_B | bench:order_ge_or_lt_of_le | no proof ≤ 10 | proved N = 8 | `rw.LE.le.subst.3@ground#7` | subst ground 1 |
| lib_R | main:A/Int.le_of_add_le_add_left | no proof ≤ 10 | proved N = 8 | `rw.Eq.symm@ground#8`, `rw.Eq.symm@ground#8`, `rw.LE.le.subst.2@ground#0`, `rw.LE.le.subst.3@ground#1` | subst ground 2, symm ground 2 |
| lib_R | main:A/Int.lt_add_of_sub_left_lt | no proof ≤ 10 | proved N = 7 | `rw.Eq.symm@ground#9`, `rw.LT.lt.subst.2@ground#0`, `rw.LT.lt.subst.3@ground#1` | subst ground 2, symm ground 1 |
| lib_R | main:B/Option.choice_eq_some/9 | timeout at N = 7 | proved N = 3 | `rw.Option.some.congr.1@H#7` | congr H 1 |

**Proved strictly and not with `rewriteLiberal`: 18** (each at a limit before strict's N, or the stop rule would have fired).

| part | goal | strict | liberal | strict on this machine (calibration, 2.5 GB) |
| --- | --- | --- | --- | --- |
| lib_B | bench:div_trans | proved N = 9 | timeout at N = 8 | timeout at N = 8 |
| lib_B | bench:list_cons_subset_cons | proved N = 8 | timeout at N = 5 | crash (oom) at N = 7 |
| lib_B | bench:list_mem_of_mem_cons_of_ne | proved N = 6 | timeout at N = 6 | proved N = 6 |
| lib_R | main:A/Std.DTreeMap.Internal.Impl.balanced_balanceL! | proved N = 10 | timeout at N = 7 | not in the calibration |
| lib_R | main:A/Std.Internal.List.getValue?_eq_some_getValueD | proved N = 6 | timeout at N = 5 | not in the calibration |
| lib_R | main:A/Std.TreeSet.max?_eq_back?_toArray | proved N = 7 | timeout at N = 6 | not in the calibration |
| lib_R | main:A/UInt64.toUSize_sub | proved N = 9 | timeout at N = 8 | not in the calibration |
| lib_R | main:A/UInt8.lt_of_le_of_ne | proved N = 7 | timeout at N = 7 | not in the calibration |
| lib_R | main:B/Int8.ofNat_bitVecToNat/4 | proved N = 6 | timeout at N = 6 | not in the calibration |
| lib_R | main:B/Std.DHashMap.Raw.get?_inter_of_not_mem_left/50 | proved N = 3 | timeout at N = 3 | not in the calibration |
| lib_R | main:B/Std.DHashMap.Raw.getD_alter_self/2 | proved N = 6 | timeout at N = 4 | not in the calibration |
| lib_R | main:B/Std.DTreeMap.Const.mem_ofList/11 | proved N = 3 | timeout at N = 3 | not in the calibration |
| lib_R | main:B/Std.DTreeMap.Internal.Impl.Const.get!_erase!_self/10 | proved N = 3 | timeout at N = 3 | not in the calibration |
| lib_R | main:B/Std.DTreeMap.Internal.Impl.Const.get!_erase!_self/8 | proved N = 4 | timeout at N = 4 | not in the calibration |
| lib_R | main:B/Std.ExtDTreeMap.Const.size_insertMany_list_le/5 | proved N = 3 | crash (oom) at N = 3 | not in the calibration |
| lib_R | main:B/Std.HashMap.Raw.getElem!_eq_getD_default/0 | proved N = 5 | timeout at N = 5 | not in the calibration |
| lib_R | main:B/UInt32.toUInt16_sub/0 | proved N = 9 | timeout at N = 8 | timeout at N = 9 |
| lib_R | main:B/UInt8.lt_of_le_of_ne/0 | proved N = 7 | timeout at N = 7 | not in the calibration |

Other outcomes that differ, goal by goal (170):

| part | goal | strict | liberal |
| --- | --- | --- | --- |
| lib_B | bench:list_forall_mem_cons | timeout at N = 10 | timeout at N = 7 |
| lib_B | bench:list_mem_append_comm | timeout at N = 7 | crash (oom) at N = 5 |
| lib_R | main:A/Array.elem_eq_contains | no proof ≤ 10 | timeout at N = 9 |
| lib_R | main:A/Array.getElem?_swap | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:A/Array.iter_equiv_iter_toList | timeout at N = 9 | timeout at N = 5 |
| lib_R | main:A/Array.toList_mkSlice_ric | timeout at N = 6 | crash (oom) at N = 5 |
| lib_R | main:A/BitVec.DivModState.umod_eq_of_lawful | timeout at N = 9 | timeout at N = 6 |
| lib_R | main:A/BitVec.getLsbD_ushiftRight | timeout at N = 8 | timeout at N = 6 |
| lib_R | main:A/BitVec.getMsbD_rotateRightAux_of_lt | timeout at N = 5 | timeout at N = 4 |
| lib_R | main:A/BitVec.neg_mul_neg | timeout at N = 4 | timeout at N = 3 |
| lib_R | main:A/BitVec.toInt_emod_two_pow | timeout at N = 10 | timeout at N = 7 |
| lib_R | main:A/BitVec.ushiftRight_xor_distrib | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:A/ISize.ofNat_mul | timeout at N = 10 | timeout at N = 8 |
| lib_R | main:A/Int.ediv_eq_iff_eq_mul_left | no proof ≤ 10 | timeout at N = 10 |
| lib_R | main:A/Int16.or_not_self | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:A/Int16.toInt_ofInt | timeout at N = 9 | timeout at N = 8 |
| lib_R | main:A/Int64.add_eq_left | timeout at N = 7 | timeout at N = 5 |
| lib_R | main:A/Int8.ofNat_div | timeout at N = 9 | timeout at N = 8 |
| lib_R | main:A/Lean.Grind.CommRing.Poly.denote_mul | timeout at N = 7 | timeout at N = 5 |
| lib_R | main:A/Lean.Grind.CommRing.instBEqPolyQ.beq_spec_1 | no proof ≤ 10 | timeout at N = 9 |
| lib_R | main:A/Lean.Grind.Field.NormNum.sub_eq | timeout at N = 7 | timeout at N = 6 |
| lib_R | main:A/List.any_toArray' | timeout at N = 8 | timeout at N = 6 |
| lib_R | main:A/List.any_wfParam | timeout at N = 6 | timeout at N = 4 |
| lib_R | main:A/List.append_right_inj | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:A/List.append_right_le_iff_of_length_eq | crash (oom) at N = 7 | crash (oom) at N = 5 |
| lib_R | main:A/List.foldl_toArray' | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:A/ListSlice.size_mkSlice_rco | timeout at N = 6 | timeout at N = 4 |
| lib_R | main:A/Nat.getElem_toList_roc | timeout at N = 7 | timeout at N = 6 |
| lib_R | main:A/Std.DHashMap.Internal.Raw₀.Const.get!_eq_default | timeout at N = 8 | crash (oom) at N = 3 |
| lib_R | main:A/Std.DHashMap.Raw.Const.get?_emptyWithCapacity | timeout at N = 6 | crash (oom) at N = 3 |
| lib_R | main:A/Std.DHashMap.Raw.Const.get?_eq_some_get!_of_contains | crash (oom) at N = 6 | timeout at N = 2 |
| lib_R | main:A/Std.DHashMap.Raw.getKeyD_diff | timeout at N = 6 | timeout at N = 3 |
| lib_R | main:A/Std.DHashMap.Raw.getKeyD_eq_fallback | timeout at N = 10 | crash (oom) at N = 6 |
| lib_R | main:A/Std.DHashMap.Raw.isEmpty_erase | timeout at N = 6 | crash (oom) at N = 3 |
| lib_R | main:A/Std.DHashMap.isEmpty_iff_forall_not_mem | timeout at N = 9 | crash (oom) at N = 7 |
| lib_R | main:A/Std.DTreeMap.Const.get!_diff_of_not_mem_left | timeout at N = 9 | timeout at N = 4 |
| lib_R | main:A/Std.DTreeMap.Internal.Impl.Const.find?_toList_eq_none_iff_not_mem | crash (oom) at N = 5 | crash (oom) at N = 4 |
| lib_R | main:A/Std.DTreeMap.Internal.Impl.Const.get!_erase!_self | timeout at N = 6 | crash (oom) at N = 4 |
| lib_R | main:A/Std.DTreeMap.Internal.Impl.Const.get!_insert!_self | timeout at N = 6 | crash (oom) at N = 4 |
| lib_R | main:A/Std.DTreeMap.Raw.Const.getD_inter_of_not_mem_right | timeout at N = 9 | crash (oom) at N = 4 |
| lib_R | main:A/Std.DTreeMap.Raw.contains_eq_false_iff_not_mem | timeout at N = 9 | timeout at N = 7 |
| lib_R | main:A/Std.Internal.List.Const.getValue?_modifyKey_self | timeout at N = 7 | timeout at N = 4 |
| lib_R | main:A/Std.Internal.List.getKey?_insertEntry_self | timeout at N = 9 | timeout at N = 6 |
| lib_R | main:A/Std.Internal.List.getValue?_filter_not_contains_of_contains_eq_false_right | timeout at N = 5 | timeout at N = 3 |
| lib_R | main:A/Std.Iter.toListRev_dropWhile_of_finite | timeout at N = 6 | timeout at N = 2 |
| lib_R | main:A/Std.Rxi.LawfulHasSize.ofMap | crash (oom) at N = 6 | crash (oom) at N = 5 |
| lib_R | main:A/Std.Sat.AIG.BinaryInput_invert_rhs | no proof ≤ 10 | timeout at N = 7 |
| lib_R | main:A/Std.WP.Assertion.NondetFun.evalsTo_apply_2 | timeout at N = 7 | timeout at N = 4 |
| lib_R | main:A/String.Pos.eq_copy_sliceTo_append_get | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:A/String.Pos.prev_le | timeout at N = 10 | timeout at N = 7 |
| lib_R | main:A/String.Pos.toSlice_le | timeout at N = 10 | timeout at N = 5 |
| lib_R | main:A/String.Slice.Pattern.Model.isLongestRevMatch_iff_isLongestRevMatchAt_ofSliceTo | timeout at N = 9 | timeout at N = 7 |
| lib_R | main:A/String.Slice.dropWhile_string_eq_dropWhile_toSlice | no proof ≤ 10 | timeout at N = 7 |
| lib_R | main:A/String.revSkip?_toSlice | timeout at N = 5 | crash (oom) at N = 4 |
| lib_R | main:A/UInt16.add_eq_left | timeout at N = 7 | timeout at N = 5 |
| lib_R | main:A/UInt16.lt_add_one | timeout at N = 8 | timeout at N = 7 |
| lib_R | main:A/UInt16.neg_eq_neg_one_mul | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:A/UInt16.ofNatLT_or | no proof ≤ 10 | timeout at N = 10 |
| lib_R | main:A/UInt16.sub_mul | timeout at N = 8 | timeout at N = 7 |
| lib_R | main:A/UInt32.sub_lt | no proof ≤ 10 | timeout at N = 9 |
| lib_R | main:A/UInt64.ofNat_sub | timeout at N = 8 | timeout at N = 7 |
| lib_R | main:A/UInt8.add_eq_left | timeout at N = 7 | timeout at N = 5 |
| lib_R | main:A/UInt8.toNat_shiftLeft | timeout at N = 10 | timeout at N = 8 |
| lib_R | main:A/UInt8.toUInt16_toUSize | timeout at N = 9 | timeout at N = 7 |
| lib_R | main:A/USize.toUInt64_shiftLeft_of_lt | timeout at N = 7 | timeout at N = 6 |
| lib_R | main:A/USize.toUInt8_mul | timeout at N = 8 | timeout at N = 6 |
| lib_R | main:A/Vector.getElem?_setIfInBounds_ne | timeout at N = 4 | crash (oom) at N = 4 |
| lib_R | main:A/Vector.mem_singleton | timeout at N = 6 | crash (oom) at N = 5 |
| lib_R | main:A/Vector.right_distrib | timeout at N = 4 | timeout at N = 3 |
| lib_R | main:A/Vector.toArray_iterFromIdx | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:A/_private.Init.Data.Int.Linear.0.Int.Internal.Linear.eq_neg_addConst_add | timeout at N = 7 | timeout at N = 6 |
| lib_R | main:A/_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.verify₁_eq_isSome_assemble₁ | no proof ≤ 10 | timeout at N = 10 |
| lib_R | main:A/_private.Std.Http.Data.URI.Encoding.0.Std.Http.URI.isHexDigit_isEncodedChar | timeout at N = 8 | timeout at N = 7 |
| lib_R | main:B/Array.append_right_inj/0 | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:B/Array.contains_filter/21 | timeout at N = 9 | timeout at N = 6 |
| lib_R | main:B/Array.eq_iff_flatten_eq/49 | timeout at N = 7 | timeout at N = 4 |
| lib_R | main:B/Array.eraseP_filter/5 | timeout at N = 5 | timeout at N = 4 |
| lib_R | main:B/Array.find?_map/12 | timeout at N = 6 | timeout at N = 4 |
| lib_R | main:B/Array.getElem_append_right'/24 | timeout at N = 7 | crash (oom) at N = 6 |
| lib_R | main:B/Array.getElem_swapIfInBounds/56 | no proof ≤ 10 | timeout at N = 5 |
| lib_R | main:B/Array.mkSlice_rio_eq_mkSlice_rio_min/2 | timeout at N = 5 | timeout at N = 4 |
| lib_R | main:B/Array.size_eq_of_beq/11 | timeout at N = 6 | timeout at N = 4 |
| lib_R | main:B/Array.size_eq_of_beq/3 | timeout at N = 7 | timeout at N = 5 |
| lib_R | main:B/Array.size_insertIdx/11 | timeout at N = 8 | timeout at N = 6 |
| lib_R | main:B/Array.size_insertIdx/16 | timeout at N = 9 | timeout at N = 5 |
| lib_R | main:B/Array.size_insertIdx/8 | timeout at N = 7 | timeout at N = 5 |
| lib_R | main:B/Array.toList_fst_unzip/4 | timeout at N = 5 | crash (oom) at N = 4 |
| lib_R | main:B/BitVec.getMsbD_rotateRight/58 | timeout at N = 7 | timeout at N = 6 |
| lib_R | main:B/BitVec.not_lt/4 | timeout at N = 8 | timeout at N = 6 |
| lib_R | main:B/BitVec.signExtend_neg_of_ne_intMin/59 | timeout at N = 10 | timeout at N = 7 |
| lib_R | main:B/BitVec.toNat_shiftConcat/3 | timeout at N = 8 | timeout at N = 6 |
| lib_R | main:B/BitVec.udiv_eq_zero_iff_eq_zero_or_lt/13 | timeout at N = 7 | timeout at N = 6 |
| lib_R | main:B/BitVec.zero_udiv/1 | timeout at N = 5 | timeout at N = 4 |
| lib_R | main:B/BitVec.zero_udiv/4 | timeout at N = 5 | timeout at N = 6 |
| lib_R | main:B/Fin.add_one_pos/81 | timeout at N = 7 | timeout at N = 5 |
| lib_R | main:B/Int.Internal.Linear.cooper_dvd_left_split_dvd2/37 | timeout at N = 7 | timeout at N = 6 |
| lib_R | main:B/Int.add_mul_bmod_self_left/4 | timeout at N = 4 | timeout at N = 3 |
| lib_R | main:B/Int.getD_toArray_roo/42 | no proof ≤ 10 | timeout at N = 6 |
| lib_R | main:B/Int.lcm_eq_natAbs_left_iff_dvd/1 | timeout at N = 8 | timeout at N = 7 |
| lib_R | main:B/Int.lcm_eq_natAbs_left_iff_dvd/3 | timeout at N = 8 | timeout at N = 7 |
| lib_R | main:B/Int.mem_toNat?/1 | timeout at N = 9 | timeout at N = 8 |
| lib_R | main:B/Int.sign_pos_iff/9 | timeout at N = 10 | timeout at N = 7 |
| lib_R | main:B/Int.size_toArray_roo/2 | timeout at N = 8 | timeout at N = 6 |
| lib_R | main:B/Int.zero_lcm/1 | timeout at N = 9 | timeout at N = 8 |
| lib_R | main:B/Int.zero_lcm/2 | timeout at N = 9 | timeout at N = 8 |
| lib_R | main:B/Int16.le_of_lt/2 | timeout at N = 7 | timeout at N = 6 |
| lib_R | main:B/Int16.toISize_mod/2 | timeout at N = 8 | timeout at N = 7 |
| lib_R | main:B/Int16.toISize_mod/3 | timeout at N = 8 | timeout at N = 6 |
| lib_R | main:B/Int64.toInt32_ofIntLE/1 | timeout at N = 9 | timeout at N = 7 |
| lib_R | main:B/Int64.toInt32_ofIntLE/5 | timeout at N = 9 | timeout at N = 8 |
| lib_R | main:B/Int8.lt_of_le_of_ne/0 | timeout at N = 8 | timeout at N = 7 |
| lib_R | main:B/Int8.lt_of_le_of_ne/2 | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:B/Int8.toInt32_ne_minValue/12 | no proof ≤ 10 | timeout at N = 10 |
| lib_R | main:B/Lean.Grind.AC.instReflBEqSeq/16 | timeout at N = 8 | timeout at N = 6 |
| lib_R | main:B/Lean.Grind.CommRing.Poly.denoteS_concat/5 | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:B/Lean.Grind.CommRing.Poly.denote_mul/7 | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:B/Lean.Grind.CommRing.Stepwise.d_step1C/0 | timeout at N = 6 | timeout at N = 4 |
| lib_R | main:B/Lean.Grind.Linarith.zero_ne_one_of_field/11 | timeout at N = 7 | timeout at N = 5 |
| lib_R | main:B/Lean.Sym.String.lt_eq_true/1 | timeout at N = 9 | timeout at N = 8 |
| lib_R | main:B/List.find?_eq_some_iff_append/67 | crash (oom) at N = 4 | timeout at N = 3 |
| lib_R | main:B/List.foldl_push_eq_append/4 | timeout at N = 5 | timeout at N = 4 |
| lib_R | main:B/List.isEmpty_eq_false_iff/2 | no proof ≤ 10 | timeout at N = 9 |
| lib_R | main:B/List.mergeSort_pair/12 | no proof ≤ 10 | timeout at N = 8 |
| lib_R | main:B/List.zipIdx_eq_nil_iff/5 | timeout at N = 7 | timeout at N = 6 |
| lib_R | main:B/Nat.Internal.Linear.Poly.denote_eq_cancelAux/12 | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:B/Nat.Internal.Linear.Poly.denote_eq_cancelAux/176 | timeout at N = 7 | timeout at N = 5 |
| lib_R | main:B/Nat.add_max_add_right/11 | timeout at N = 10 | timeout at N = 5 |
| lib_R | main:B/Nat.getElem!_toArray_ric/1 | timeout at N = 8 | timeout at N = 7 |
| lib_R | main:B/Nat.toArray_rco_eq_singleton_append_iff/10 | timeout at N = 5 | timeout at N = 4 |
| lib_R | main:B/Nat.toArray_rco_eq_singleton_append_iff/18 | timeout at N = 5 | timeout at N = 4 |
| lib_R | main:B/Nat.zero_or/6 | timeout at N = 7 | timeout at N = 6 |
| lib_R | main:B/Rat.num_inv/6 | timeout at N = 9 | timeout at N = 7 |
| lib_R | main:B/Rat.zpow_pos/1 | no proof ≤ 10 | timeout at N = 10 |
| lib_R | main:B/Std.DHashMap.Const.get!_insertIfNew/5 | timeout at N = 7 | timeout at N = 5 |
| lib_R | main:B/Std.DHashMap.Const.get!_insertIfNew/6 | timeout at N = 8 | timeout at N = 5 |
| lib_R | main:B/Std.DHashMap.Const.getKey_alter_self/16 | timeout at N = 9 | timeout at N = 6 |
| lib_R | main:B/Std.DHashMap.Internal.Raw₀.Const.get!_diff_of_contains_right/3 | timeout at N = 6 | crash (oom) at N = 3 |
| lib_R | main:B/Std.DHashMap.Internal.Raw₀.Const.get_eq_of_equiv/8 | timeout at N = 7 | crash (oom) at N = 4 |
| lib_R | main:B/Std.DHashMap.Internal.Raw₀.Const.size_alter/26 | timeout at N = 7 | crash (oom) at N = 3 |
| lib_R | main:B/Std.DHashMap.Raw.Const.mem_iff_isSome_get?/13 | timeout at N = 5 | crash (oom) at N = 3 |
| lib_R | main:B/Std.DHashMap.Raw.Equiv.inter_congr/5 | timeout at N = 5 | timeout at N = 3 |
| lib_R | main:B/Std.DTreeMap.Internal.Impl.Const.get!_diff_of_contains_eq_false_left/4 | timeout at N = 8 | timeout at N = 5 |
| lib_R | main:B/Std.DTreeMap.Internal.Impl.Const.get!ₘ_eq_getValue!/0 | timeout at N = 8 | crash (oom) at N = 5 |
| lib_R | main:B/Std.DTreeMap.Internal.Impl.Equiv.constGetEntryGE!_eq/3 | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:B/Std.DTreeMap.Internal.Impl.get!_insertMany_list_of_mem/3 | timeout at N = 9 | timeout at N = 6 |
| lib_R | main:B/Std.DTreeMap.Internal.Impl.getD_union_of_contains_eq_false_left/10 | timeout at N = 9 | timeout at N = 6 |
| lib_R | main:B/Std.DTreeMap.Internal.Impl.getKey?_inter_of_contains_eq_false_left/4 | timeout at N = 8 | timeout at N = 5 |
| lib_R | main:B/Std.DTreeMap.Raw.mem_of_mem_union_of_not_mem_left/0 | timeout at N = 9 | timeout at N = 5 |
| lib_R | main:B/Std.DTreeMap.getKey?_diff_of_not_mem_right/0 | timeout at N = 6 | timeout at N = 4 |
| lib_R | main:B/Std.Do.WP.pure/6 | timeout at N = 6 | timeout at N = 5 |
| lib_R | main:B/Std.Internal.List.getValue?_filter_not_contains_of_contains_eq_false_right/0 | timeout at N = 5 | timeout at N = 3 |
| lib_R | main:B/Std.Internal.List.getValue?_filter_not_contains_of_contains_eq_false_right/6 | no proof ≤ 10 | timeout at N = 5 |
| lib_R | main:B/Std.Sat.AIG.relabel_size_eq_size/0 | timeout at N = 8 | timeout at N = 4 |
| lib_R | main:B/Std.instLawfulBEqOrdOfLawfulOrderOrdOfLawfulOrderBEq/3 | timeout at N = 8 | timeout at N = 5 |
| lib_R | main:B/String.Pos.Raw.isValidForSlice_iff_isSome_utf8DecodeChar?/151 | no proof ≤ 10 | timeout at N = 9 |
| lib_R | main:B/String.Pos.startPos_lt_iff/6 | no proof ≤ 10 | timeout at N = 7 |
| lib_R | main:B/String.Slice.Pattern.Model.Char.instNoSuffixPatternModelChar/12 | timeout at N = 8 | timeout at N = 7 |
| lib_R | main:B/String.Slice.Pattern.Model.Char.instNoSuffixPatternModelChar/3 | no proof ≤ 10 | timeout at N = 9 |
| lib_R | main:B/String.Slice.Pattern.Model.isLongestRevMatch_iff_isLongestRevMatchAt_ofSliceTo/1 | timeout at N = 7 | timeout at N = 6 |
| lib_R | main:B/String.Slice.Pos.ofSliceTo_lt_iff/13 | no proof ≤ 10 | timeout at N = 7 |
| lib_R | main:B/String.Slice.all_slice_iff/5 | no proof ≤ 10 | timeout at N = 10 |
| lib_R | main:B/String.Slice.sliceTo_sliceTo/12 | timeout at N = 5 | timeout at N = 4 |
| lib_R | main:B/String.Slice.utf8ByteSize_sliceFrom/2 | timeout at N = 7 | timeout at N = 4 |
| lib_R | main:B/String.Slice.utf8ByteSize_sliceFrom/4 | timeout at N = 8 | timeout at N = 6 |
| lib_R | main:B/UInt16.lt_iff_le_and_ne/0 | timeout at N = 10 | timeout at N = 9 |
| lib_R | main:B/UInt64.lt_add_one/5 | timeout at N = 9 | timeout at N = 7 |
| lib_R | main:B/UInt64.toUInt8_le/7 | timeout at N = 9 | timeout at N = 8 |
| lib_R | main:B/UInt8.toUInt64_sub/3 | timeout at N = 8 | timeout at N = 7 |
| lib_R | main:B/USize.eq_of_toBitVec_eq/3 | timeout at N = 9 | timeout at N = 8 |
| lib_R | main:B/USize.toUInt8_shiftLeft/45 | timeout at N = 8 | timeout at N = 7 |

### The five named goals

| goal | part | strict | liberal | rules the proof uses |
| --- | --- | --- | --- | --- |
| bench:list_mem_singleton | lib_B (B_all with `rewriteLiberal`) | no proof ≤ 10 | proved N = 4 | `rw.app:P#1.subst.0@root#0` |
| bench:order_ge_or_lt_of_le | lib_B (B_all with `rewriteLiberal`) | no proof ≤ 10 | proved N = 8 | `rw.LE.le.subst.3@ground#7` |
| bench:list_forall_mem_cons | lib_B (B_all with `rewriteLiberal`) | timeout at N = 10 | timeout at N = 7 | — |
| main:B/Option.choice_eq_some/9 | lib_named (9a-3's setting with cases and `rewriteLiberal`) | timeout at N = 7 (9a-3) | proved N = 3 | `rw.Option.some.congr.1@root#2` |
| main:A/Int.le_of_add_le_add_left | lib_named (9a-3's setting with cases and `rewriteLiberal`) | no proof ≤ 10 (9a-3) | proved N = 8 | `rw.Eq.symm@ground#8`, `rw.Eq.symm@ground#8`, `rw.LE.le.subst.2@ground#0`, `rw.LE.le.subst.3@ground#1` |

### Sizes and rules at N = 5 (`countOnly`)

Strict: 9b's `rwtrimcases`; liberal: `rwtrimcaseslib` (the same with `rewriteLiberal`), on every spec of groups F and R.

- Consistency check, `rewriteLiberal` off, the first 10 specs of R and of F in both of 9b's settings: 40 of 40 records equal 9b's (fields encode_ms, forest_ms, hwm_mb aside).

| group | specs | pairs measured | clauses, strict | clauses, liberal | pooled ratio | median ratio per spec | max ratio | rules kept, liberal | rules kept, strict | internal errors, strict | internal errors, liberal | liberal not measured (any cause) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| F | 49 | 48 | 262,123,191 | 473,231,165 | 1.805 | 1.787 | 37.742 | 829 | 373 | 0 | 1 | 1 |
| R | 400 | 400 | 1,732,223,680 | 11,471,049,423 | 6.622 | 3.472 | 275.099 | 8548 | 3220 | 0 | 0 | 0 |

Only the specs that compiled in both settings are compared ("pairs measured"). The internal errors are listed in section 5.


Clauses by family, pooled over the pairs measured:

| family | F strict | F liberal | F ratio | R strict | R liberal | R ratio |
| --- | --- | --- | --- | --- | --- | --- |
| 1 node assignment | 22,470 | 33,921 | 1.510 | 154,118 | 319,292 | 2.072 |
| 2 tree shape | 21,083 | 29,508 | 1.400 | 168,275 | 303,641 | 1.804 |
| 3 context (local hypotheses, ancestors) | 14,516 | 17,755 | 1.223 | 92,936 | 144,440 | 1.554 |
| 4 matching | 3,561,078 | 8,387,506 | 2.355 | 25,487,810 | 113,136,319 | 4.439 |
| 5 decomposition | 185,599,599 | 313,704,465 | 1.690 | 1,296,885,561 | 9,532,463,428 | 7.350 |
| 6 links (environment copies) | 1,027,956 | 1,594,238 | 1.551 | 7,623,638 | 19,240,482 | 2.524 |
| 7 eigenvariables, occurs check, scope | 1,189,241 | 1,633,559 | 1.374 | 10,199,110 | 25,491,874 | 2.499 |
| 8 groundness | 70,388,666 | 147,353,363 | 2.093 | 391,393,679 | 1,779,601,710 | 4.547 |
| 10 symmetry breaking | 1,130 | 1,332 | 1.179 | 12,644 | 14,190 | 1.122 |
| 11 node bounds | 4,382 | 6,691 | 1.527 | 20,567 | 38,740 | 1.884 |
| 12 cases (case children, resume) | 3,886 | 4,931 | 1.269 | 1,584 | 2,205 | 1.392 |
| 13 cases (case and resume links) | 289,184 | 463,896 | 1.604 | 183,758 | 293,102 | 1.595 |

Rules kept after trimming, by variant, kind and row, summed over the specs of each group (the same pairs):

| group | kind | row | strict | liberal |
| --- | --- | --- | --- | --- |
| F | subst | H | 9 | 90 |
| F | subst | ground | 65 | 115 |
| F | subst | root | 6 | 10 |
| F | congr | H | 25 | 119 |
| F | congr | ground | 151 | 304 |
| F | congr | root | 21 | 23 |
| F | refl | H | 25 | 34 |
| F | refl | ground | 7 | 16 |
| F | refl | root | 2 | 3 |
| F | symm | H | 18 | 35 |
| F | symm | ground | 4 | 18 |
| F | symm | root | 2 | 3 |
| F | trans | H | 19 | 24 |
| F | trans | ground | 12 | 27 |
| F | trans | root | 7 | 8 |
| F | **made, before trimming** |  | 507 | 1255 |
| R | subst | H | 39 | 723 |
| R | subst | ground | 350 | 580 |
| R | subst | root | 89 | 129 |
| R | congr | H | 146 | 1234 |
| R | congr | ground | 751 | 1795 |
| R | congr | root | 105 | 514 |
| R | refl | H | 314 | 649 |
| R | refl | ground | 255 | 388 |
| R | refl | root | 37 | 192 |
| R | symm | H | 317 | 624 |
| R | symm | ground | 257 | 397 |
| R | symm | root | 38 | 189 |
| R | trans | H | 169 | 421 |
| R | trans | ground | 296 | 502 |
| R | trans | root | 57 | 211 |
| R | **made, before trimming** |  | 4610 | 12697 |

Rules kept in the runs, by variant, kind and row (summed over each part's runs that record them):

| part | runs with both | kind | row | strict | liberal |
| --- | --- | --- | --- | --- | --- |
| lib_B | 39 | subst | H | 0 | 16 |
| lib_B | 39 | subst | ground | 10 | 37 |
| lib_B | 39 | subst | root | 0 | 35 |
| lib_B | 39 | congr | H | 0 | 33 |
| lib_B | 39 | congr | ground | 21 | 85 |
| lib_B | 39 | congr | root | 0 | 24 |
| lib_B | 39 | refl | H | 4 | 12 |
| lib_B | 39 | refl | ground | 15 | 41 |
| lib_B | 39 | refl | root | 1 | 18 |
| lib_B | 39 | symm | H | 4 | 12 |
| lib_B | 39 | symm | ground | 15 | 41 |
| lib_B | 39 | symm | root | 1 | 18 |
| lib_B | 39 | trans | H | 4 | 12 |
| lib_B | 39 | trans | ground | 15 | 47 |
| lib_B | 39 | trans | root | 1 | 19 |
| lib_R | 375 | subst | H | 35 | 599 |
| lib_R | 375 | subst | ground | 331 | 557 |
| lib_R | 375 | subst | root | 70 | 109 |
| lib_R | 375 | congr | H | 127 | 998 |
| lib_R | 375 | congr | ground | 723 | 1727 |
| lib_R | 375 | congr | root | 87 | 444 |
| lib_R | 375 | refl | H | 260 | 502 |
| lib_R | 375 | refl | ground | 243 | 377 |
| lib_R | 375 | refl | root | 32 | 172 |
| lib_R | 375 | symm | H | 267 | 496 |
| lib_R | 375 | symm | ground | 245 | 387 |
| lib_R | 375 | symm | root | 33 | 175 |
| lib_R | 375 | trans | H | 146 | 343 |
| lib_R | 375 | trans | ground | 281 | 483 |
| lib_R | 375 | trans | root | 52 | 194 |

## 5. A loose bound variable in the liberal selection

- Liberal sizes (`rwtrimcaseslib`): 1 of 449 specs raised an internal error (0.2%; the owner's limit is 10%). Strict (9b's `rwtrimcases`): 0.
- Runs of every part (calibration, memory reruns, liberal): 0 of 649 results have an outcome other than proved, no proof ≤ 10, timeout or crash; none is an internal error. The compiler's shape check runs on every rule it installs, so every rule of a finished run matched its selection.

| point | group | setting | rule |
| --- | --- | --- | --- |
| main:A/List.getElem?_of_mem | F | rwtrimcaseslib | `rw.Exists.congr.1@H#23` |

The message of each, as recorded:

- `main:A/List.getElem?_of_mem|rwtrimcaseslib`:

  ```
  solve_by_sat: internal: the compiled rule rw.Exists.congr.1@H#23 is [c:Eq(lvl:succ(lvl:zero), sort(lvl:zero), c:Exists(lvl:zero, c:LT.lt(lvl:zero, c:Nat, c:instLTNat, ?i#102, c:List.length(?u_1#99, ?α#100, ?l#101)), ?a#103), c:Exists(lvl:zero, c:LT.lt(lvl:zero, c:Nat, c:instLTNat, ?i#102, c:List.length(?u_1#99, ?α#100, ?l#101)), ?b#104)),
   c:Eq(lvl:succ(lvl:zero), pi(c:LT.lt(lvl:zero, c:Nat, c:instLTNat, ?i#102, c:List.length(?u_1#99, ?α#100, ?l#101)), sort(lvl:zero)), ?a#103, ?b#104)] (local to none), not the clause [c:Eq(lvl:succ(lvl:zero), sort(lvl:zero), c:Exists(lvl:zero, c:LT.lt(lvl:zero, c:Nat, c:instLTNat, bvar:0, c:List.length(?rw.Exists.congr.1@H#23.κ0, ?rw.Exists.congr.1@H#23.κ1, ?rw.Exists.congr.1@H#23.κ2)), ?rw.Exists.congr.1@H#23.a), c:Exists(lvl:zero, c:LT.lt(lvl:zero, c:Nat, c:instLTNat, bvar:0, c:List.length(?rw.Exists.congr.1@H#23.κ0, ?rw.Exists.congr.1@H#23.κ1, ?rw.Exists.congr.1@H#23.κ2)), ?rw.Exists.congr.1@H#23.b)),
   c:Eq(lvl:succ(lvl:zero), pi(c:LT.lt(lvl:zero, c:Nat, c:instLTNat, bvar:0, c:List.length(?rw.Exists.congr.1@H#23.κ0, ?rw.Exists.congr.1@H#23.κ1, ?rw.Exists.congr.1@H#23.κ2)), sort(lvl:zero)), ?rw.Exists.congr.1@H#23.a, ?rw.Exists.congr.1@H#23.b)] (local to none) of the selection (M9_PLAN 3.1)
  ```

**Diagnosis** (from the record and `SolveBySat/Forest.lean`, `Rules.select`; nothing was changed):

- The liberal variant visits every node of every atom (`nodePaths atom #[]`) and makes a rule at each term position, with no check on the path from the atom to the node. It therefore reaches nodes under a binder (a `lam` body) of the H statement. The node's context (`blank`) keeps its non-term arguments as they are, so a bound variable of the enclosing binder stays loose in it (`bvar:0`, the `i` of the H lemma's outer `∃ i`). The compiler builds the rule's statement from the term and abstracts that variable as a clause variable (`?i`), so the compiled clause differs from the selection's, and the shape check raises the internal error. The rule is global (`local to none`), not local to a case.
- Strict selection never makes such a rule, as far as the code shows: a spine runs from an atom's root down to a source symbol, and each step must be a term position of the node it leaves (`isTerm`, from the node's signature). A binder node (`lam`, `pi`) has no signature, so a spine that passes one is counted as broken and gives no rule. No strict rule is made below a binder.
- The fix belongs to the selection-breadth stage (owner, 1 December 2026); 9b-m changes nothing in `SolveBySat/`.

