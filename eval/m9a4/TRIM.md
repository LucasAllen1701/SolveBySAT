# 9a-4: trimming that keeps every proof (M9_PLAN 6.3)

Written by `eval/m9a4/report.py` from the data files of `eval/m9a4/` and `eval/m9a3/`. The argument, the definitions and the cases left out are in NOTES.md ("9a-4: trimming that keeps every proof").

## 1. The argument

A generated rule is left out only when a kept clause duplicates it (equal up to a renaming of variables and the order of premises) or covers it (it is an instance under one substitution σ, up to the order of premises). Seven conditions are checked, among them: σ sends each variable to a variable of the rule's frame or to a ground term that occurs in a kept atom; the types agree; and no premise has binders or local clauses. Under them, every proof that uses the rule becomes a proof with the same nodes that uses the covering clause. The argument was written in NOTES.md, checked against SPEC 6.3 to 6.10, before building. Cases where it gives no proof are left out of the trimming: a compound non-ground value of σ, premises with binders or local clauses, data positions, types that cannot be checked, and ground values that occur only in rules.

Shape matches (condition 1) that were kept, by the first condition that fails, over the 400 specs:

| condition | matches |
| --- | ---: |
| 3: a non-ground compound value | 256 |
| 4: a ground value only in rules | 35 |
| 5: variable types differ | 3 |
| 6: data positions | 27 |

## 2. The tests

Each line is the summary line of a test's output (`eval/m9a4/tests/`).

- `lean_trim`:
  - M2.lean: 19 calls (8 proved, 7 no proof, 4 other errors, 0 under a testing mutation) equal off and on; with rules 2, with rules left out 0
  - M3.lean: 29 calls (12 proved, 17 no proof, 0 other errors, 0 under a testing mutation) equal off and on; with rules 4, with rules left out 0
  - M4Lean.lean: 15 calls (7 proved, 7 no proof, 1 other errors, 0 under a testing mutation) equal off and on; with rules 9, with rules left out 9
  - M5Lean.lean: 20 calls (8 proved, 12 no proof, 0 other errors, 0 under a testing mutation) equal off and on; with rules 6, with rules left out 5
  - M7Lean.lean: 18 calls (11 proved, 7 no proof, 0 other errors, 0 under a testing mutation) equal off and on; with rules 18, with rules left out 8
  - M8Probe.lean: 13 calls (8 proved, 5 no proof, 0 other errors, 0 under a testing mutation) equal off and on; with rules 13, with rules left out 11
  - M8C1Lean.lean: 8 calls (3 proved, 5 no proof, 0 other errors, 0 under a testing mutation) equal off and on; with rules 4, with rules left out 4
  - M9Lean.lean: 69 calls (20 proved, 42 no proof, 7 other errors, 9 under a testing mutation) equal off and on; with rules 62, with rules left out 36
  - Lean suite, rewriteTrim off and on: 191 calls (77 proved with the same least size, 102 no proof, 12 other errors, all equal); 118 calls with rules, 73 with rules left out
  - PASS Lean suite with rewriteTrim: no proof lost, every least N unchanged, the model check passes
- `offswitch_54`:
  - PASS off-switch: 54 of 54 DIMACS files byte-identical to eval/m8b/dimacs_md5.txt
- `offswitch_trim_off`:
  - PASS off-switch (rewriteTrim off): 20 of 20 DIMACS files byte-identical to 9a-3's code
- `stopcheck`:
  - PASS a decoder failure: a decoder failure (M9_PLAN 6.3): decoder_bug: kernel
  - PASS proved at a higher N: proved at N = 4, 9a-3 at N = 3 (M9_PLAN 6.3)
  - PASS proved at a lower N: proved at N = 2, 9a-3 at N = 3 (M9_PLAN 6.3)
  - PASS no proof up to Nmax: a lost proof (M9_PLAN 6.3): no proof up to N = 10; 9a-3 proved it at N = 3
  - PASS UNSAT at 9a-3's N, then a timeout: a lost proof (M9_PLAN 6.3): unsat at N = 3; 9a-3 proved it at N = 3
  - PASS the early exit at 9a-3's N: a lost proof (M9_PLAN 6.3): early_exit at N = 3; 9a-3 proved it at N = 3
  - PASS a crash after passing 9a-3's N: a lost proof (M9_PLAN 6.3): a crash at N = 4, after passing N = 3; 9a-3 proved it at N = 3
  - PASS not in the expectations: the goal is not in the 9a-4 expectations
  - PASS agree: proved at 9a-3's N: no stop
  - PASS agree: a timeout before 9a-3's N: no stop
  - PASS agree: a timeout at 9a-3's N: no stop
  - PASS agree: a memout at 9a-3's N: no stop
  - PASS agree: 9a-3 at a limit, now proved (reported): no stop
  - PASS agree: 9a-3 at a limit, now no proof: no stop
  - PASS 9a-4 driver, true expectation: exit 0 (proved 2)
  - PASS 9a-4 driver, hand-made different N: exit 11: STOP: proved at N = 2, 9a-3 at N = 1 (M9_PLAN 6.3) on main:B/UInt16.toFin_ofNatTruncate_of_le/0 (the 9a-4 stop rule, M9_PLAN 6.3)
  - PASS 9a-4 stop rule (M9_PLAN 6.3)
- `test_m9diff`:
  - differential with rules: 600 forests (593 with rules, 4902 rules), 3000 comparisons, 773 provable, 430 proofs use a generated rule, 0 mismatches [152s]
  - PASS differential with rules (need ≥ 2500 comparisons, ≥ 100 proofs using a rule, 0 mismatches)
  - differential with trimming: 286 forests with rules left out (719 rules), 1430 comparisons, 88 of them where the untrimmed proof uses a rule left out, 0 mismatches
  - PASS differential with trimming (need ≥ 500 comparisons, ≥ 50 with a rule left out in use, 0 mismatches)
  - mutation (one rule left out that is neither a duplicate nor covered): 121 forests, 605 comparisons, 236 mismatches
  - PASS trimming mutation caught (need > 0 mismatches)
  - selection dropped (liberal rules): 1000 comparisons, 0 proofs lost, 12 proofs gained, 0 mismatches [71s]
  - PASS selection dropped: no proof lost, 0 mismatches

## 3. The measurement (countOnly, N = 5)

With `rewriteTrim` off, 400 of 400 specs give 9a-3's `sizes_N5` record in every field but times and memory.

| group | specs | rules made | left out: duplicate | covered | kept | clauses, 9a-3 | clauses, trimmed | ratio |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1: 8a's rewriting goals, Tier B | 100 | 1,320 | 64 | 315 | 941 | 502,457,224 | 440,171,795 | 0.8760 |
| 1: 8a's rewriting goals, Tier A | 50 | 683 | 20 | 203 | 460 | 445,123,773 | 393,116,394 | 0.8832 |
| 1: 8a's controls | 50 | 349 | 33 | 53 | 263 | 91,875,742 | 72,972,863 | 0.7943 |
| 2: fresh rewriting goals, Tier B | 100 | 1,217 | 53 | 301 | 863 | 382,205,329 | 324,173,718 | 0.8482 |
| 2: fresh rewriting goals, Tier A | 50 | 726 | 30 | 233 | 463 | 407,826,265 | 338,547,177 | 0.8301 |
| 3: fresh controls | 50 | 294 | 28 | 55 | 211 | 65,693,820 | 49,459,626 | 0.7529 |
| the 300 rewriting specs | 300 | 3,946 | 167 | 1,052 | 2,727 | 1,737,612,591 | 1,496,009,084 | 0.8610 |
| all 400 | 400 | 4,589 | 228 | 1,160 | 3,201 | 1,895,182,153 | 1,618,441,573 | 0.8540 |

**The rules left out**, by reason, kind and row (the row of the rule left out), over the 400 specs:

| reason | kind | ground | root | H | total |
| --- | --- | ---: | ---: | ---: | ---: |
| duplicate | subst | 166 | 35 | 4 | 205 |
| duplicate | congr | 15 | 0 | 1 | 16 |
| duplicate | refl | 0 | 0 | 7 | 7 |
| covered | subst | 116 | 20 | 0 | 136 |
| covered | congr | 31 | 50 | 0 | 81 |
| covered | refl | 348 | 95 | 0 | 443 |
| covered | symm | 312 | 100 | 0 | 412 |
| covered | trans | 65 | 23 | 0 | 88 |

**The covering clause**:

| reason | covered by | rules |
| --- | --- | ---: |
| covered | a clause of H or a local hypothesis | 130 |
| covered | a generated rule | 1030 |
| duplicate | a clause of H or a local hypothesis | 23 |
| duplicate | a generated rule | 205 |

**The most frequent pairs** (rule left out, reason, covering clause; rule names without their index):

| rule left out | reason | covered by | times |
| --- | --- | --- | ---: |
| `rw.Eq.refl@ground` | covered | `rw.Eq.refl@H` | 340 |
| `rw.Eq.symm@ground` | covered | `rw.Eq.symm@H` | 312 |
| `rw.Eq.subst.1@ground` | duplicate | `rw.Eq.trans@ground` | 166 |
| `rw.Eq.subst.1@ground` | covered | `Eq.trans` | 110 |
| `rw.Eq.symm@root` | covered | `rw.Eq.symm@H` | 100 |
| `rw.Eq.refl@root` | covered | `rw.Eq.refl@H` | 94 |
| `rw.Eq.trans@ground` | covered | `rw.Eq.trans@H` | 65 |
| `rw.Eq.subst.1@root` | duplicate | `rw.Eq.trans@root` | 35 |
| `rw.Eq.trans@root` | covered | `rw.Eq.trans@H` | 23 |
| `rw.Eq.subst.1@root` | covered | `Eq.trans` | 9 |
| `rw.Eq.congr.1@ground` | covered | `rw.Eq.congr.1@H` | 8 |
| `rw.Eq.congr.2@ground` | covered | `rw.Eq.congr.2@H` | 8 |
| `rw.Eq.refl@ground` | covered | `rfl` | 8 |
| `rw.Eq.refl@H` | duplicate | `rfl` | 7 |
| `rw.Eq.subst.2@root` | covered | `rw.Eq.subst.2@H` | 7 |

**Clauses per family**, pooled over the 300 rewriting specs (N = 5):

| family | 9a-3 (rewriteTrim off) | rewriteTrim on | ratio |
| --- | ---: | ---: | ---: |
| 1 node assignment | 164,040 | 127,464 | 0.7770 |
| 10 symmetry breaking | 9,776 | 9,776 | 1.0000 |
| 11 node bounds | 16,158 | 13,376 | 0.8278 |
| 2 tree shape | 163,431 | 135,838 | 0.8312 |
| 3 context (local hypotheses, ancestors) | 86,872 | 73,386 | 0.8448 |
| 4 matching | 37,019,973 | 22,130,410 | 0.5978 |
| 5 decomposition | 1,257,459,435 | 1,103,580,137 | 0.8776 |
| 6 links (environment copies) | 7,643,964 | 6,189,588 | 0.8097 |
| 7 eigenvariables, occurs check, scope | 9,244,661 | 8,850,710 | 0.9574 |
| 8 groundness | 425,804,281 | 354,898,399 | 0.8335 |
| all | 1,737,612,591 | 1,496,009,084 | 0.8610 |

Per spec (the 300 rewriting specs), the ratio of clauses: median 0.8901, smallest 0.5671, largest 1.0000; 25 specs unchanged (no rule left out, or none that changes the CNF).

## 4. The decision rule (6.3)

Pooled clauses at N = 5 over the 300 rewriting specs: 9a-3 1,737,612,591, `rewriteTrim` on 1,496,009,084, ratio 0.8610, against the threshold 0.9. The ratio is at most 0.9, so the 400 runs of 9a-3 are repeated with `rewriteTrim` on (section 5).

## 5. The rerun

9a-3's 400 specs, settings and limits, with `rewriteTrim` on (`SOLVE_BY_SAT_EVAL_FLAGS=nodeBounds,exclusivePairs,iffEq,rewrite,rewriteTrim`) and the 6.3 stop rule in the driver (exit 11). Runs recorded: 400 of 400. The stop rule did not fire.

Driver time over all sessions (pilot and full): 9a-3 2.53 h, 9a-4 2.57 h. The pilot projected 7.5 h: it counted each pilot crash at the 300 s watchdog, while every crash was the memory cap at well under that.

### 5.1 Proofs, by group

| group | runs | proved (9a-4) | proved (9a-3) | same N | other N | lost | gained |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1: 8a's rewriting goals, Tier B | 100 | 38 | 38 | 38 | 0 | 0 | 0 |
| 1: 8a's rewriting goals, Tier A | 50 | 7 | 7 | 7 | 0 | 0 | 0 |
| 1: 8a's controls | 50 | 49 | 49 | 49 | 0 | 0 | 0 |
| 2: fresh rewriting goals, Tier B | 100 | 41 | 41 | 41 | 0 | 0 | 0 |
| 2: fresh rewriting goals, Tier A | 50 | 9 | 8 | 8 | 0 | 0 | 1 |
| 3: fresh controls | 50 | 50 | 50 | 50 | 0 | 0 | 0 |
| all | 400 | 194 | 193 | 193 | 0 | 0 | 1 |

### 5.2 Outcomes, 9a-3 against 9a-4

The N compared is the largest N a run got to: the proof's N, the N of a timeout or of no proof up to Nmax, and the last N of a crash (all crashes are the memory cap, `oom`, in the SAT phase).

| 9a-3 | 9a-4 | same N | higher N | lower N |
| --- | --- | ---: | ---: | ---: |
| crash | crash | 51 | 16 | 0 |
| crash | no_proof_le_Nmax | 1 | 0 | 0 |
| crash | timeout | 2 | 0 | 0 |
| no_proof_le_Nmax | no_proof_le_Nmax | 26 | 0 | 0 |
| proved | proved | 193 | 0 | 0 |
| timeout | crash | 0 | 12 | 0 |
| timeout | no_proof_le_Nmax | 2 | 1 | 0 |
| timeout | proved | 0 | 1 | 0 |
| timeout | timeout | 41 | 54 | 0 |

Crashes in 9a-4 by cause and phase: oom in sat: 79. A run that timed out at N in 9a-3 and crashes at a higher N has had its limit moved: trimming made N fast enough to finish with no proof, and the next N's CNF passed the 2.5 GB cap before the time limit.

### 5.3 Proofs found where 9a-3 hit a limit

| goal | group | 9a-3 | 9a-4 | time 9a-3 | time 9a-4 | rules left out |
| --- | --- | --- | --- | ---: | ---: | ---: |
| `main:A/Nat.add_right_comm` | rewrite_A | timeout at N=5 | proved, N=6 | 25.7 s | 21.1 s | 1 |

Proofs of 9a-3 lost or found at another N: 0.

### 5.4 The goals proved in both

- 193 goals, every one at 9a-3's N; 171 with the same skeleton (a different CNF can lead the solver to another proof of the same size).
- Clauses at the proof's N, pooled: 9a-3 109,126,742, 9a-4 92,813,666, ratio 0.8505; per goal median 0.9656, smallest 0.5177, largest 1.0000.
- Total time (shard, encoding and solving), pooled: 9a-3 582 s, 9a-4 460 s, ratio 0.790.

### 5.5 Goal by goal: every run whose outcome or N changed

89 of 400 runs; every other run has 9a-3's outcome and N.

| goal | group | 9a-3 | 9a-4 | time 9a-3 | time 9a-4 |
| --- | --- | --- | --- | ---: | ---: |
| `main:A/Array.getElem?_swap` | rewrite_A | crash N=4 | crash N=5 | 32.9 s | 64.3 s |
| `main:A/BitVec.DivModState.umod_eq_of_lawful` | rewrite_A | crash N=8 | crash N=9 | 58.3 s | 67.9 s |
| `main:A/BitVec.allOnes_or` | g1_rewrite_A | timeout N=5 | crash N=6 | 42.7 s | 42.1 s |
| `main:A/BitVec.getLsbD_ushiftRight` | rewrite_A | timeout N=6 | timeout N=7 | 41.5 s | 35.8 s |
| `main:A/BitVec.neg_mul_neg` | rewrite_A | crash N=3 | crash N=4 | 25.9 s | 45.7 s |
| `main:A/Int16.or_not_self` | rewrite_A | timeout N=5 | crash N=6 | 38.7 s | 42.6 s |
| `main:A/Int16.toInt_ofInt` | rewrite_A | timeout N=8 | timeout N=9 | 46.5 s | 51.9 s |
| `main:A/Lean.Grind.CommRing.Poly.denote_mul` | g1_rewrite_A | crash N=5 | crash N=6 | 49.2 s | 62.0 s |
| `main:A/Nat.add_right_comm` | rewrite_A | timeout N=5 | proved N=6 | 25.7 s | 21.1 s |
| `main:A/Nat.getElem_toList_roc` | rewrite_A | timeout N=6 | timeout N=7 | 38.4 s | 54.3 s |
| `main:A/Std.DTreeMap.Const.get!_diff_of_not_mem_left` | rewrite_A | crash N=7 | crash N=8 | 51.3 s | 73.3 s |
| `main:A/Std.DTreeMap.Internal.Impl.balanced_balanceL!` | rewrite_A | crash N=8 | crash N=9 | 48.3 s | 63.1 s |
| `main:A/Std.Internal.List.getKey?_insertEntry_self` | g1_rewrite_A | crash N=8 | crash N=9 | 53.6 s | 61.3 s |
| `main:A/String.Pos.eq_copy_sliceTo_append_get` | rewrite_A | crash N=5 | crash N=6 | 42.4 s | 59.1 s |
| `main:A/String.Slice.Pattern.Model.dropEndWhile_eq_self_iff_or` | rewrite_A | timeout N=4 | crash N=5 | 35.7 s | 52.8 s |
| `main:A/UInt16.add_eq_left` | rewrite_A | timeout N=5 | crash N=6 | 57.7 s | 62.0 s |
| `main:A/UInt16.ofNatLT_or` | rewrite_A | timeout N=10 | no_proof_le_Nmax N=10 | 77.1 s | 37.6 s |
| `main:A/UInt16.sub_mul` | g1_rewrite_A | timeout N=6 | timeout N=7 | 34.1 s | 47.0 s |
| `main:A/UInt64.ofFin_and` | g1_rewrite_A | timeout N=6 | timeout N=7 | 37.1 s | 44.6 s |
| `main:A/UInt64.toUInt8_le` | rewrite_A | crash N=10 | no_proof_le_Nmax N=10 | 64.6 s | 65.7 s |
| `main:A/UInt64.toUSize_sub` | g1_rewrite_A | timeout N=7 | timeout N=9 | 36.9 s | 66.1 s |
| `main:A/UInt8.add_eq_left` | rewrite_A | timeout N=5 | crash N=6 | 57.6 s | 62.0 s |
| `main:A/UInt8.toNat_shiftLeft` | g1_rewrite_A | timeout N=8 | crash N=10 | 64.6 s | 85.4 s |
| `main:A/UInt8.toUInt16_toUSize` | rewrite_A | timeout N=7 | timeout N=9 | 36.0 s | 55.6 s |
| `main:A/USize.toUInt8_mul` | g1_rewrite_A | timeout N=6 | timeout N=7 | 39.4 s | 41.1 s |
| `main:A/_private.Init.Data.Int.Linear.0.Int.Internal.Linear.eq_neg_addConst_add` | g1_rewrite_A | timeout N=6 | timeout N=7 | 37.5 s | 43.3 s |
| `main:A/_private.Std.Http.Data.URI.Encoding.0.Std.Http.URI.isHexDigit_isEncodedChar` | g1_rewrite_A | timeout N=7 | timeout N=8 | 42.4 s | 62.5 s |
| `main:B/Array.eq_iff_flatten_eq/49` | g1_rewrite_B | timeout N=5 | crash N=6 | 44.8 s | 48.8 s |
| `main:B/Array.eraseP_filter/5` | rewrite_B | crash N=5 | timeout N=5 | 38.4 s | 54.7 s |
| `main:B/Array.find?_map/12` | g1_rewrite_B | timeout N=5 | timeout N=6 | 41.5 s | 49.1 s |
| `main:B/Array.getElem_append_right'/24` | g1_rewrite_B | crash N=5 | crash N=6 | 36.0 s | 52.8 s |
| `main:B/Array.mkSlice_rio_eq_mkSlice_rio_min/2` | rewrite_B | timeout N=4 | crash N=5 | 44.5 s | 43.6 s |
| `main:B/Array.size_eq_of_beq/11` | rewrite_B | timeout N=5 | timeout N=6 | 37.8 s | 60.7 s |
| `main:B/Array.size_insertIdx/11` | g1_rewrite_B | timeout N=7 | timeout N=8 | 49.6 s | 60.2 s |
| `main:B/Array.size_insertIdx/16` | rewrite_B | timeout N=8 | timeout N=9 | 34.7 s | 46.6 s |
| `main:B/Array.size_insertIdx/8` | g1_rewrite_B | timeout N=6 | timeout N=7 | 47.6 s | 50.2 s |
| `main:B/Array.toList_fst_unzip/4` | g1_rewrite_B | crash N=4 | crash N=5 | 31.5 s | 51.4 s |
| `main:B/BitVec.neg_mul_neg/1` | rewrite_B | crash N=3 | crash N=4 | 25.7 s | 44.9 s |
| `main:B/BitVec.not_lt/4` | rewrite_B | timeout N=7 | timeout N=8 | 44.4 s | 53.6 s |
| `main:B/BitVec.toNat_shiftConcat/3` | g1_rewrite_B | timeout N=6 | timeout N=7 | 35.2 s | 36.1 s |
| `main:B/BitVec.udiv_eq_zero_iff_eq_zero_or_lt/13` | rewrite_B | timeout N=6 | timeout N=7 | 47.4 s | 59.8 s |
| `main:B/BitVec.zero_udiv/1` | rewrite_B | timeout N=4 | crash N=5 | 36.3 s | 40.2 s |
| `main:B/Int.Internal.Linear.cooper_dvd_left_split_dvd2/37` | g1_rewrite_B | timeout N=6 | timeout N=7 | 39.6 s | 50.3 s |
| `main:B/Int.add_mul_bmod_self_left/4` | rewrite_B | crash N=4 | timeout N=4 | 44.4 s | 56.2 s |
| `main:B/Int.getD_toArray_roo/42` | rewrite_B | timeout N=9 | no_proof_le_Nmax N=10 | 35.7 s | 26.2 s |
| `main:B/Int.lcm_eq_natAbs_left_iff_dvd/3` | rewrite_B | timeout N=6 | timeout N=8 | 30.2 s | 55.0 s |
| `main:B/Int.mem_toNat?/1` | rewrite_B | crash N=8 | crash N=9 | 56.8 s | 77.3 s |
| `main:B/Int.sign_pos_iff/9` | rewrite_B | timeout N=8 | timeout N=9 | 34.9 s | 35.7 s |
| `main:B/Int.size_toArray_roo/2` | rewrite_B | timeout N=6 | timeout N=7 | 29.6 s | 33.5 s |
| `main:B/Int.zero_lcm/1` | g1_rewrite_B | timeout N=7 | timeout N=8 | 31.9 s | 33.4 s |
| `main:B/Int16.le_of_lt/2` | g1_rewrite_B | timeout N=6 | crash N=7 | 55.0 s | 55.2 s |
| `main:B/Int16.toISize_mod/2` | g1_rewrite_B | timeout N=7 | timeout N=8 | 51.0 s | 51.7 s |
| `main:B/Int16.toISize_mod/3` | g1_rewrite_B | timeout N=6 | timeout N=7 | 41.1 s | 42.6 s |
| `main:B/Int64.add_eq_left/11` | rewrite_B | timeout N=6 | timeout N=7 | 40.5 s | 49.3 s |
| `main:B/Int64.toInt32_ofIntLE/1` | g1_rewrite_B | timeout N=7 | timeout N=8 | 37.7 s | 34.5 s |
| `main:B/Int64.toInt32_ofIntLE/5` | g1_rewrite_B | timeout N=7 | timeout N=8 | 29.5 s | 31.1 s |
| `main:B/Int8.lt_of_le_of_ne/2` | g1_rewrite_B | timeout N=5 | timeout N=6 | 34.9 s | 51.5 s |
| `main:B/Lean.Grind.AC.instReflBEqSeq/16` | rewrite_B | timeout N=7 | timeout N=8 | 36.9 s | 38.2 s |
| `main:B/Lean.Grind.CommRing.Poly.denote_mul/7` | rewrite_B | timeout N=5 | timeout N=6 | 35.7 s | 44.7 s |
| `main:B/Lean.Grind.Linarith.zero_ne_one_of_field/11` | g1_rewrite_B | timeout N=6 | timeout N=7 | 47.4 s | 56.8 s |
| `main:B/Lean.Sym.String.lt_eq_true/1` | g1_rewrite_B | timeout N=7 | timeout N=8 | 34.7 s | 35.9 s |
| `main:B/List.foldl_push_eq_append/4` | rewrite_B | crash N=4 | crash N=5 | 26.9 s | 39.1 s |
| `main:B/List.mergeSort_pair/30` | g1_rewrite_B | crash N=3 | crash N=4 | 28.1 s | 49.4 s |
| `main:B/List.zipIdx_eq_nil_iff/5` | g1_rewrite_B | timeout N=6 | timeout N=7 | 38.7 s | 67.5 s |
| `main:B/Nat.Internal.Linear.Poly.denote_eq_cancelAux/12` | g1_rewrite_B | timeout N=5 | timeout N=6 | 34.6 s | 51.3 s |
| `main:B/Nat.Internal.Linear.Poly.denote_eq_cancelAux/176` | g1_rewrite_B | timeout N=5 | timeout N=6 | 32.5 s | 36.9 s |
| `main:B/Nat.add_max_add_right/11` | g1_rewrite_B | timeout N=8 | timeout N=10 | 54.6 s | 65.6 s |
| `main:B/Nat.getElem!_toArray_ric/1` | g1_rewrite_B | timeout N=6 | timeout N=7 | 39.1 s | 47.4 s |
| `main:B/Nat.toArray_rco_eq_singleton_append_iff/10` | g1_rewrite_B | timeout N=4 | timeout N=5 | 29.7 s | 57.7 s |
| `main:B/Rat.num_inv/6` | rewrite_B | timeout N=7 | timeout N=9 | 38.0 s | 66.3 s |
| `main:B/Std.DHashMap.Const.get!_insertIfNew/5` | rewrite_B | timeout N=6 | timeout N=7 | 43.2 s | 53.3 s |
| `main:B/Std.DTreeMap.Internal.Impl.Const.get!_diff_of_contains_eq_false_left/4` | rewrite_B | timeout N=7 | timeout N=8 | 36.0 s | 50.6 s |
| `main:B/Std.DTreeMap.getKey?_diff_of_not_mem_right/0` | rewrite_B | timeout N=5 | timeout N=6 | 34.0 s | 56.5 s |
| `main:B/Std.Sat.AIG.relabel_size_eq_size/0` | g1_rewrite_B | timeout N=6 | timeout N=8 | 41.3 s | 57.7 s |
| `main:B/Std.instLawfulBEqOrdOfLawfulOrderOrdOfLawfulOrderBEq/3` | g1_rewrite_B | timeout N=6 | crash N=7 | 49.8 s | 48.5 s |
| `main:B/String.Slice.Pattern.Model.Char.instNoSuffixPatternModelChar/12` | rewrite_B | timeout N=7 | timeout N=8 | 45.1 s | 43.2 s |
| `main:B/String.Slice.Pattern.Model.Char.instNoSuffixPatternModelChar/3` | rewrite_B | timeout N=10 | no_proof_le_Nmax N=10 | 47.0 s | 19.6 s |
| `main:B/String.Slice.sliceTo_sliceTo/12` | g1_rewrite_B | timeout N=4 | crash N=5 | 36.3 s | 36.2 s |
| `main:B/String.Slice.utf8ByteSize_sliceFrom/2` | g1_rewrite_B | timeout N=5 | timeout N=6 | 32.9 s | 37.7 s |
| `main:B/String.Slice.utf8ByteSize_sliceFrom/4` | rewrite_B | timeout N=6 | timeout N=7 | 40.2 s | 43.1 s |
| `main:B/UInt16.lt_iff_le_and_ne/0` | rewrite_B | crash N=8 | crash N=9 | 47.8 s | 66.8 s |
| `main:B/UInt32.toUInt16_sub/0` | g1_rewrite_B | timeout N=8 | timeout N=9 | 60.2 s | 68.3 s |
| `main:B/UInt64.lt_add_one/5` | g1_rewrite_B | timeout N=8 | timeout N=10 | 64.0 s | 65.6 s |
| `main:B/UInt64.toUInt16_xor/3` | rewrite_B | crash N=5 | crash N=6 | 37.3 s | 53.9 s |
| `main:B/UInt64.toUInt8_le/7` | g1_rewrite_B | timeout N=8 | timeout N=9 | 32.0 s | 40.5 s |
| `main:B/UInt8.toUInt64_sub/3` | rewrite_B | timeout N=7 | timeout N=8 | 43.4 s | 50.2 s |
| `main:B/USize.eq_of_toBitVec_eq/3` | rewrite_B | timeout N=8 | timeout N=9 | 46.2 s | 50.0 s |
| `main:B/USize.toUInt8_shiftLeft/45` | rewrite_B | timeout N=7 | timeout N=8 | 47.0 s | 37.0 s |
| `main:B/_private.Init.Data.String.Decode.0.ByteArray.utf8DecodeChar?.isUTF8ContinuationByte_of_assemble₃_eq_some_right/22` | rewrite_B | timeout N=7 | timeout N=9 | 46.6 s | 58.6 s |

