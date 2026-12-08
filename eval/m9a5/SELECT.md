# 9a-5: selection breadth (M9_PLAN 6.7)

Written by `eval/m9a5/report.py` from the data files in `eval/m9a5/` (and 9b's and 9b-m's specs and sizes). Every run and every size here is on the new machine (i7-3930K, 15 GiB) at the 10 GB cap, with milestone 7's limits (solver 20 s per call, N loop 120 s, watchdog 300 s, N from 1 to 10), except 9b's strict sizes, whose clause counts do not depend on the machine.

## 1. The fix to the liberal variant, and the sweep

The liberal variant makes no rule at an occurrence whose context has a bound variable whose binder is outside the context. The sweep compiled, without solving, every spec of 9a-3, 9b and 9b-m in every setting it was run in, with the code before the fix and after it, and compared the rules made (name, key, context, row, compiled clause), the rules dropped and the rules trimmed.

| flags | specs | compiled before | compiled after | rules compared |
| --- | --- | --- | --- | --- |
| `nodeBounds,exclusivePairs,iffEq,rewrite` | 400 | 400 | 400 | 4589 |
| `nodeBounds,exclusivePairs,iffEq,rewrite,cases,rewriteLiberal` | 2 | 2 | 2 | 40 |
| `nodeBounds,exclusivePairs,rewriteTrim` | 40 | 40 | 40 | 0 |
| `nodeBounds,exclusivePairs,rewriteTrim,cases` | 40 | 40 | 40 | 0 |
| `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite` | 489 | 489 | 489 | 3636 |
| `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases` | 489 | 489 | 489 | 3694 |
| `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases,rewriteLiberal` | 489 | 488 | 489 | 9843 |

- Compilations compared where compilation succeeded before: 1948; **differences: 0**.
- Failed to compile before the fix: 1.
  - `main:A/List.getElem?_of_mem|nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases,rewriteLiberal`: before, internal_error; after, ok with 28 rules.
- The count `liberal_extra_total` (liberal candidates outside strict selection) changed for 2 compilations, of 1 spec(s): `main:A/List.getElem?_of_mem|nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite` 24 → 23, `main:A/List.getElem?_of_mem|nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases` 24 → 23.
- The liberal sizes of `main:A/List.getElem?_of_mem` again (`rwtrimcaseslib`, N = 5): 19,753,693 clauses, 3,236,376 variables, 28 rules kept, peak 740 MB; strict, 3,973,862 clauses.

## 2. The invariant

strict ⊆ `typed` ⊆ `untyped` ⊆ `reach` ⊆ liberal (fixed), by key, before trimming, on the keys selected and on the keys of the rules built (the equality core included).

| group | flags | specs | compiled in all five | violations (selected) | violations (built) |
| --- | --- | --- | --- | --- | --- |
| B | `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite` | 40 | 40 | 0 | 0 |
| B | `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases` | 40 | 40 | 0 | 0 |
| F | `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite` | 49 | 49 | 0 | 0 |
| F | `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases` | 49 | 49 | 0 | 0 |
| R | `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite` | 400 | 400 | 0 | 0 |
| R | `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases` | 400 | 400 | 0 | 0 |
| named | `nodeBounds,exclusivePairs,iffEq,rewrite,cases` | 2 | 2 | 0 | 0 |

- 980 records; internal errors 0; violations 0.
- Keys selected, before building and trimming, summed over the specs (9b's setting with `cases`):

| group | strict | typed | untyped | reach | liberal |
| --- | --- | --- | --- | --- | --- |
| F | 369 | 778 | 793 | 822 | 1115 |
| R | 1988 | 4836 | 5213 | 5831 | 7581 |

## 3. Qualification and the choice

A goal qualifies for a version if every rule (by key, the equality core included) of one of its recorded liberal proofs is among the version's rules before trimming, for that proof's spec and setting; failing that, if its one run with the version is proved at or below the liberal proof's N. Keys of each proof missing from each variant:

| goal | proof (9b-m part) | N | keys used | missing, strict | missing, typed | missing, untyped | missing, reach | missing, liberal |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| list_mem_singleton | lib_B | 4 | 1 | 1 | 0 | 0 | 0 | 0 |
| order_ge_or_lt_of_le | lib_B | 8 | 1 | 1 | 0 | 0 | 0 | 0 |
| A/Int.le_of_add_le_add_left | lib_R | 8 | 3 | 2 | 0 | 0 | 0 | 0 |
| A/Int.le_of_add_le_add_left | lib_named | 8 | 3 | 2 | 0 | 0 | 0 | 0 |
| A/Int.lt_add_of_sub_left_lt | lib_R | 7 | 3 | 1 | 0 | 0 | 0 | 0 |
| B/Option.choice_eq_some/9 | lib_R | 3 | 1 | 1 | 0 | 0 | 0 | 0 |
| B/Option.choice_eq_some/9 | lib_named | 3 | 1 | 1 | 0 | 0 | 0 | 0 |

Qualification by the check (pairs of goal and version that fail it and need a run: 0):

| goal | typed | untyped | reach |
| --- | --- | --- | --- |
| list_mem_singleton | yes | yes | yes |
| order_ge_or_lt_of_le | yes | yes | yes |
| A/Int.le_of_add_le_add_left | yes | yes | yes |
| A/Int.lt_add_of_sub_left_lt | yes | yes | yes |
| B/Option.choice_eq_some/9 | yes | yes | yes |

**The choice, by 6.7's rule: `typed`.**

The keys each proof uses that strict selection lacks:

- list_mem_singleton (lib_B): `subst|root|1|app(?P#1, □)`
- order_ge_or_lt_of_le (lib_B): `subst|ground|4|c:LE.le(lvl:zero, c:Nat, c:instLENat, □, □)`
- A/Int.le_of_add_le_add_left (lib_R): `subst|ground|3|c:LE.le(lvl:zero, c:Int, c:Int.instLEInt, □, □)`, `subst|ground|4|c:LE.le(lvl:zero, c:Int, c:Int.instLEInt, □, □)`
- A/Int.le_of_add_le_add_left (lib_named): `subst|ground|3|c:LE.le(lvl:zero, c:Int, c:Int.instLEInt, □, □)`, `subst|ground|4|c:LE.le(lvl:zero, c:Int, c:Int.instLEInt, □, □)`
- A/Int.lt_add_of_sub_left_lt (lib_R): `subst|ground|3|c:LT.lt(lvl:zero, c:Int, c:Int.instLTInt, □, □)`
- B/Option.choice_eq_some/9 (lib_R): `congr|H|2|c:Option.some(?κ0, ?κ1, □)`
- B/Option.choice_eq_some/9 (lib_named): `congr|root|2|c:Option.some(lvl:param:u_1, ?α#0, □)`

## 4. Sizes at N = 5, per version (`countOnly`)

On every spec of groups F and R, 9b's setting with `cases` (`rwtrimcases`); each version is the same with `rewriteMiddle` and that version (`rwtrimcasesmid<version>`). Strict is 9b's `rwtrimcases`, liberal 9b-m's `rwtrimcaseslib` with section 1's record for the one spec that failed before the fix. Rules are those kept after trimming; "made" is before trimming.

| group | variant | specs | clauses | / strict, pooled | / strict, median | / strict, max | specs over 10× strict | / liberal, pooled | / liberal, median | specs below strict | specs above liberal | rules kept | rules made | max peak MB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| F | strict | 49 | 266,097,053 | 1.000 | 1.000 | 1.000 | 0 | 0.540 | 0.553 | 0 | 0 | 378 | 515 | 731 |
| F | typed | 49 | 420,866,058 | 1.582 | 1.555 | 37.742 | 1 | 0.854 | 0.944 | 0 | 0 | 679 | 952 | 751 |
| F | untyped | 49 | 442,452,047 | 1.663 | 1.688 | 37.742 | 1 | 0.897 | 0.944 | 0 | 0 | 708 | 985 | 751 |
| F | reach | 49 | 443,612,408 | 1.667 | 1.694 | 37.742 | 1 | 0.900 | 0.947 | 0 | 0 | 731 | 1034 | 751 |
| F | liberal | 49 | 492,984,858 | 1.853 | 1.810 | 37.742 | 4 | 1.000 | 1.000 | 0 | 0 | 857 | 1303 | 753 |
| R | strict | 400 | 1,732,223,680 | 1.000 | 1.000 | 1.000 | 0 | 0.151 | 0.288 | 0 | 0 | 3220 | 4610 | 737 |
| R | typed | 400 | 6,743,343,106 | 3.893 | 1.844 | 124.367 | 18 | 0.588 | 0.789 | 0 | 0 | 5788 | 8431 | 809 |
| R | untyped | 400 | 7,862,164,733 | 4.539 | 2.639 | 165.446 | 37 | 0.685 | 0.883 | 0 | 0 | 6549 | 9204 | 809 |
| R | reach | 400 | 8,752,068,185 | 5.053 | 3.083 | 275.099 | 67 | 0.763 | 0.930 | 0 | 0 | 7428 | 10567 | 808 |
| R | liberal | 400 | 11,471,049,423 | 6.622 | 3.472 | 275.099 | 91 | 1.000 | 1.000 | 0 | 0 | 8548 | 12697 | 823 |

- Internal errors in the sizes: strict 0, typed 0, untyped 0, reach 0, liberal 0.

Clauses by family, pooled over the specs measured, with the ratio to strict:

| family | F strict | F typed | F untyped | F reach | F liberal | R strict | R typed | R untyped | R reach | R liberal |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 node assignment | 22,746 | 1.37 | 1.40 | 1.41 | 1.53 | 154,118 | 1.53 | 1.68 | 1.86 | 2.07 |
| 2 tree shape | 21,385 | 1.30 | 1.32 | 1.32 | 1.41 | 168,275 | 1.40 | 1.51 | 1.64 | 1.80 |
| 3 context (local hypotheses, ancestors) | 14,729 | 1.16 | 1.18 | 1.18 | 1.23 | 92,936 | 1.27 | 1.35 | 1.46 | 1.55 |
| 4 matching | 3,577,618 | 1.93 | 1.97 | 1.98 | 2.41 | 25,487,810 | 2.69 | 2.97 | 3.44 | 4.44 |
| 5 decomposition | 188,972,793 | 1.47 | 1.57 | 1.57 | 1.74 | 1,296,885,561 | 4.17 | 4.96 | 5.53 | 7.35 |
| 6 links (environment copies) | 1,051,388 | 1.39 | 1.43 | 1.43 | 1.57 | 7,623,638 | 1.74 | 1.92 | 2.20 | 2.52 |
| 7 eigenvariables, occurs check, scope | 1,242,330 | 1.24 | 1.29 | 1.30 | 1.39 | 10,199,110 | 1.81 | 2.02 | 2.23 | 2.50 |
| 8 groundness | 70,882,662 | 1.87 | 1.91 | 1.91 | 2.14 | 391,393,679 | 3.15 | 3.38 | 3.70 | 4.55 |
| 10 symmetry breaking | 1,152 | 1.18 | 1.18 | 1.18 | 1.18 | 12,644 | 1.04 | 1.06 | 1.09 | 1.12 |
| 11 node bounds | 4,432 | 1.32 | 1.36 | 1.40 | 1.55 | 20,567 | 1.38 | 1.51 | 1.63 | 1.88 |
| 12 cases (case children, resume) | 3,990 | 1.18 | 1.19 | 1.19 | 1.28 | 1,584 | 1.19 | 1.27 | 1.30 | 1.39 |
| 13 cases (case and resume links) | 301,828 | 1.41 | 1.43 | 1.43 | 1.63 | 183,758 | 1.32 | 1.44 | 1.48 | 1.60 |

Rules kept after trimming, by kind and row, summed over the specs:

| group | kind | row | strict | typed | untyped | reach | liberal |
| --- | --- | --- | --- | --- | --- | --- | --- |
| F | subst | H | 9 | 57 | 62 | 62 | 93 |
| F | subst | ground | 65 | 105 | 109 | 109 | 117 |
| F | subst | root | 7 | 8 | 8 | 8 | 10 |
| F | congr | H | 25 | 102 | 106 | 107 | 125 |
| F | congr | ground | 151 | 257 | 258 | 267 | 306 |
| F | congr | root | 21 | 21 | 21 | 22 | 25 |
| F | refl | H | 26 | 30 | 34 | 34 | 37 |
| F | refl | ground | 7 | 9 | 10 | 13 | 17 |
| F | refl | root | 2 | 3 | 3 | 4 | 3 |
| F | symm | H | 19 | 28 | 32 | 32 | 38 |
| F | symm | ground | 4 | 12 | 13 | 16 | 19 |
| F | symm | root | 2 | 2 | 2 | 3 | 3 |
| F | trans | H | 20 | 22 | 26 | 26 | 27 |
| F | trans | ground | 12 | 14 | 15 | 18 | 28 |
| F | trans | root | 8 | 9 | 9 | 10 | 9 |
| R | subst | H | 39 | 390 | 448 | 455 | 723 |
| R | subst | ground | 350 | 358 | 413 | 445 | 580 |
| R | subst | root | 89 | 114 | 115 | 144 | 129 |
| R | congr | H | 146 | 955 | 1070 | 1090 | 1234 |
| R | congr | ground | 751 | 1415 | 1541 | 1646 | 1795 |
| R | congr | root | 105 | 238 | 241 | 457 | 514 |
| R | refl | H | 314 | 501 | 582 | 591 | 649 |
| R | refl | ground | 255 | 257 | 309 | 343 | 388 |
| R | refl | root | 37 | 68 | 69 | 180 | 192 |
| R | symm | H | 317 | 482 | 563 | 572 | 624 |
| R | symm | ground | 257 | 265 | 317 | 351 | 397 |
| R | symm | root | 38 | 63 | 64 | 175 | 189 |
| R | trans | H | 169 | 278 | 359 | 368 | 421 |
| R | trans | ground | 296 | 330 | 383 | 424 | 502 |
| R | trans | root | 57 | 74 | 75 | 187 | 211 |

- Rows where a narrower variant keeps more rules than a wider one after trimming: 3 (F refl root, F trans root, R subst root). Trimming leaves out a rule that another rule of the same set duplicates or covers, so a wider set can leave out more; the invariant of section 2 is on the rules before trimming.

## 5. The runs: `typed` against strict selection, on this machine

strict_B and strict_R: groups B and R with `nodeBounds,exclusivePairs,rewriteTrim,iffEq,rewrite,cases` (9b's B_all and R settings), the same-machine baseline. mid_B and mid_R: the same with `rewriteMiddle` (`typed`). 10 GB, one run per shard of 50, stop rules on (exit 14).

| part | results | proved | no proof ≤ 10 | solver timeout | crash (oom) | crash (watchdog) | other |
| --- | --- | --- | --- | --- | --- | --- | --- |
| strict_B | 40 | 29 | 4 | 7 | 0 | 0 | 0 |
| strict_R | 400 | 196 | 27 | 176 | 1 | 0 | 0 |
| mid_B | 40 | 30 | 2 | 8 | 0 | 0 | 0 |
| mid_R | 400 | 194 | 15 | 185 | 6 | 0 | 0 |

- The stop rules, checked again over every result (each mid result against the same spec's strict result): 880 results, **0 stops**.
- The largest `memory.peak` of a shard's slice, per part: strict_B 5,733 MB, strict_R 10,000 MB, mid_B 6,928 MB, mid_R 10,000 MB.

Group B: outcome with strict selection (rows) against `typed` (columns), 40 specs:

| strict \ typed | proved | no proof ≤ 10 | solver timeout |
| --- | --- | --- | --- |
| proved | 28 | 0 | 1 |
| no proof ≤ 10 | 2 | 2 | 0 |
| solver timeout | 0 | 0 | 7 |

- Proved by both: 28; at a lower N with `typed`: 0; at a higher N: 0; at the same N: 28.
- Total time of a run proved by both, `typed` over strict: median 0.96, pooled 1.16.
- Same outcome class, at a different N (a solver timeout or a crash, each at its last N): 3 specs, 3 at a lower N with `typed`, 0 at a higher N.
- Specs whose outcome class differs: 3 (proved by one variant only: 2 by typed, 1 by strict):

| spec | strict | typed | rules used by the middle proof (each use) |
| --- | --- | --- | --- |
| `bench:order_ge_or_lt_of_le` | no proof ≤ 10 | proved N = 8 | `rw.LE.le.subst.3@ground#1` |
| `bench:list_mem_of_mem_cons_of_ne` | proved N = 6 | timeout at N = 6 | — |
| `bench:list_mem_singleton` | no proof ≤ 10 | proved N = 4 | `rw.app:P#1.subst.0@root#0` |

Group R: outcome with strict selection (rows) against `typed` (columns), 400 specs:

| strict \ typed | proved | no proof ≤ 10 | solver timeout | crash (oom) |
| --- | --- | --- | --- | --- |
| proved | 191 | 0 | 5 | 0 |
| no proof ≤ 10 | 2 | 15 | 10 | 0 |
| solver timeout | 1 | 0 | 170 | 5 |
| crash (oom) | 0 | 0 | 0 | 1 |

- Proved by both: 191; at a lower N with `typed`: 0; at a higher N: 0; at the same N: 191.
- Total time of a run proved by both, `typed` over strict: median 1.13, pooled 1.96.
- Same outcome class, at a different N (a solver timeout or a crash, each at its last N): 127 specs, 123 at a lower N with `typed`, 4 at a higher N.
- Specs whose outcome class differs: 23 (proved by one variant only: 3 by typed, 5 by strict):

| spec | strict | typed | rules used by the middle proof (each use) |
| --- | --- | --- | --- |
| `main:B/Option.choice_eq_some/9` | timeout at N = 7 | proved N = 3 | `rw.Option.some.congr.1@H#4` |
| `main:B/Rat.zpow_pos/1` | no proof ≤ 10 | timeout at N = 10 | — |
| `main:B/String.Pos.Raw.isValidForSlice_iff_isSome_utf8DecodeChar?/151` | no proof ≤ 10 | timeout at N = 9 | — |
| `main:A/List.append_right_le_iff_of_length_eq` | timeout at N = 6 | crash (oom) at N = 5 | — |
| `main:A/Vector.right_distrib` | timeout at N = 4 | crash (oom) at N = 4 | — |
| `main:A/Int.le_of_add_le_add_left` | no proof ≤ 10 | proved N = 8 | `rw.LE.le.subst.3@ground#1`, `rw.Eq.symm@ground#6`, `rw.LE.le.subst.2@ground#0`, `rw.Eq.symm@ground#6` |
| `main:A/String.revSkip?_toSlice` | timeout at N = 5 | crash (oom) at N = 4 | — |
| `main:A/Std.DHashMap.Raw.Const.get?_eq_some_get!_of_contains` | timeout at N = 5 | crash (oom) at N = 3 | — |
| `main:B/Std.DTreeMap.Internal.Impl.Const.get!_erase!_self/10` | proved N = 3 | timeout at N = 3 | — |
| `main:B/Std.HashMap.Raw.getElem!_eq_getD_default/0` | proved N = 5 | timeout at N = 5 | — |
| `main:B/List.mergeSort_pair/12` | no proof ≤ 10 | timeout at N = 9 | — |
| `main:B/Array.getElem_swapIfInBounds/56` | no proof ≤ 10 | timeout at N = 6 | — |
| `main:B/String.Slice.Pattern.Model.Char.instNoSuffixPatternModelChar/3` | no proof ≤ 10 | timeout at N = 8 | — |
| `main:B/String.Slice.Pos.ofSliceTo_lt_iff/13` | no proof ≤ 10 | timeout at N = 7 | — |
| `main:B/Int.getD_toArray_roo/42` | no proof ≤ 10 | timeout at N = 6 | — |
| `main:A/Std.DTreeMap.Internal.Impl.Const.get!_insert!_self` | timeout at N = 6 | crash (oom) at N = 4 | — |
| `main:A/Std.Internal.List.getValue?_eq_some_getValueD` | proved N = 6 | timeout at N = 5 | — |
| `main:A/UInt64.toUInt8_le` | no proof ≤ 10 | timeout at N = 10 | — |
| `main:A/Lean.Grind.CommRing.instBEqPolyQ.beq_spec_1` | no proof ≤ 10 | timeout at N = 9 | — |
| `main:A/Std.Sat.AIG.BinaryInput_invert_rhs` | no proof ≤ 10 | timeout at N = 10 | — |
| `main:A/Int.lt_add_of_sub_left_lt` | no proof ≤ 10 | proved N = 7 | `rw.LT.lt.subst.3@ground#1`, `rw.LT.lt.subst.2@ground#0`, `rw.Eq.symm@ground#7` |
| `main:A/String.Pos.prevn_zero` | proved N = 6 | timeout at N = 5 | — |
| `main:A/Nat.add_right_comm` | proved N = 6 | timeout at N = 5 | — |

### The five goals proved only with the liberal variant in 9b-m

| goal | group | liberal N (9b-m) | strict (here) | typed (here) | rules used by the typed proof (each use) |
| --- | --- | --- | --- | --- | --- |
| list_mem_singleton | B | 4 | no proof ≤ 10 | proved N = 4 | `rw.app:P#1.subst.0@root#0` |
| order_ge_or_lt_of_le | B | 8 | no proof ≤ 10 | proved N = 8 | `rw.LE.le.subst.3@ground#1` |
| A/Int.le_of_add_le_add_left | R | 8 | no proof ≤ 10 | proved N = 8 | `rw.LE.le.subst.3@ground#1`, `rw.Eq.symm@ground#6`, `rw.LE.le.subst.2@ground#0`, `rw.Eq.symm@ground#6` |
| A/Int.lt_add_of_sub_left_lt | R | 7 | no proof ≤ 10 | proved N = 7 | `rw.LT.lt.subst.3@ground#1`, `rw.LT.lt.subst.2@ground#0`, `rw.Eq.symm@ground#7` |
| B/Option.choice_eq_some/9 | R | 3 | timeout at N = 7 | proved N = 3 | `rw.Option.some.congr.1@H#4` |

## 6. Random forests: each version against the liberal variant

From `diff/test_m9a5diff.txt` (`test_m9a5diff 600 4`): the differentials, encoder against reference prover, with each version's rules, and, reported rather than tested, how often the reference prover with the liberal rules finds a proof at a lower N (≤ 5).

- PASS differential typed: 600 forests, 6076 rules, 3000 comparisons, 795 provable, 453 proofs use a generated rule, 0 mismatches (need ≥ 2500 comparisons, ≥ 100 using a rule, 0 mismatches)
- PASS differential untyped: 600 forests, 6796 rules, 3000 comparisons, 795 provable, 453 proofs use a generated rule, 0 mismatches (need ≥ 2500 comparisons, ≥ 100 using a rule, 0 mismatches)
- PASS differential reach: 600 forests, 7003 rules, 3000 comparisons, 795 provable, 455 proofs use a generated rule, 0 mismatches (need ≥ 2500 comparisons, ≥ 100 using a rule, 0 mismatches)
- PASS strict ⊆ typed ⊆ untyped ⊆ reach ⊆ liberal on 600 random forests
- reported: liberal rules give a proof at a lower N (≤ 5) than strict selection's on 12 of 600 forests
- reported: liberal rules give a proof at a lower N (≤ 5) than typed's on 0 of 600 forests; typed lower than strict on 12
- reported: liberal rules give a proof at a lower N (≤ 5) than untyped's on 0 of 600 forests; untyped lower than strict on 12
- reported: liberal rules give a proof at a lower N (≤ 5) than reach's on 0 of 600 forests; reach lower than strict on 12
- Hand-made forests: 24 assertions passed, 6 mutation checks caught, 0 failures.

