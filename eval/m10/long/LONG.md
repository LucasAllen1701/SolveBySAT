# Long runs on the owner's goals (10d-fix-4, M10_PLAN 7.8.2)

Written by `eval/m10/long/report.py` from `manifest.jsonl` and `results.jsonl` (`run.py`); do not edit.

The goal files (`goals/`, written by `make_goals.py`) are `eval/m10/owner/Test2.lean` (md5 `7ecd968c…`) up to the goal's theorem, `set_option maxHeartbeats 0`, and the theorem with the call in place of the tactics named (group C: over Q1's proof of `my_mul_left_cancel`, `eval/m10/fix4/checks.txt`); the owner's tags are in scope. Each phase is one `lake lean` (compiled) on the milestone 10 machine (Intel Core i5-10400, 31 GiB, no swap), one at a time, under the 24 GB cap (`MemoryMax=24G`, `MemorySwapMax=0`), `vm.overcommit_memory = 1`. Group L: the search, the call with `(maxNodes := 16) (timeout := 3600)`; the one shot, `(nodes := k + 2) (timeout := 10800)`, only after a search that stopped at its time limit at N = k. Group C: C1 to C6 with `(maxNodes := 16) (timeout := 3600)`, C7 to C10 (`solve_by_sat!`) with `(maxNodes := 16) (timeout := 7200)`, each phase with the full limit.

Times: the run's wall time is that of `lake lean` on the file (Lean's start and the file's other declarations included); a phase's time is the summary's total. Per N, the step's time is the summary's; the solving time is the life of the CaDiCaL process that solved it (seen by polling every 0.1 s, matched to the step by its input's clause count; a solve under 0.1 s is not seen and shows as 0.0), and the encoding time is the step's time less the solving time. Counts are as the summary prints them (three significant digits), or exact (with thousands separators) when the solver's process was seen and its input's header read. Peak memory: the cap's `memory.peak` (Lean and its solvers).

Goals done: 24 of 24.

## The goals

| goal | theorem | call | phase | end | time | largest SAT problem | peak memory | proof: pinned call |
| --- | --- | --- | --- | --- | ---: | --- | ---: | --- |
| L1 | `myAddAssoc` | `solve_by_sat [myAddSucc]` | search | proof, N = 9 (minimal) | 544 s (9.1 min) | 4,598,989 clauses (N = 9) | 1.6 GiB | `solve_by_sat only [myAddSucc] (nodes := 9)` |
| L2 | `myMulSucc` | `solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm]` | search | time limit at N = 9 | 3602 s (1.00 h) | 10,987,800 clauses (N = 9) | 3.5 GiB |  |
| L2 | `myMulSucc` | `solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm]` | oneshot | time limit at N = 11 | 10802 s (3.00 h) | 17,996,076 clauses (N = 11) | 5.4 GiB |  |
| L3 | `myDistrib` | `solve_by_sat [myAddSucc, myMulSucc, myAddAssoc]` | search | time limit at N = 9 | 3601 s (1.00 h) | 9,333,413 clauses (N = 9) | 2.9 GiB |  |
| L3 | `myDistrib` | `solve_by_sat [myAddSucc, myMulSucc, myAddAssoc]` | oneshot | time limit at N = 11 | 10802 s (3.00 h) | 15,789,964 clauses (N = 11) | 4.8 GiB |  |
| L4 | `myRightDistrib` | `solve_by_sat [myMulComm, myDistrib]` | search | proof, N = 9 (minimal) | 492 s (8.2 min) | 6,917,720 clauses (N = 9) | 2.4 GiB | `solve_by_sat only [myMulComm, myDistrib] (nodes := 9)` |
| L5 | `myMulAssoc` | `solve_by_sat [myMulSucc, myDistrib]` | search | proof, N = 9 (minimal) | 968 s (16.1 min) | 8,739,673 clauses (N = 9) | 2.8 GiB | `solve_by_sat only [myMulSucc, myDistrib] (nodes := 9)` |
| L6 | `my_mul_right_eq_one` | `solve_by_sat [mySuccAdd]` | search | proof, N = 9 (minimal) | 2509 s (41.8 min) | 6,412,445 clauses (N = 9) | 2.2 GiB | `solve_by_sat only [mySuccAdd, mySuccInj, my_add_right_eq_zero] (nodes := 9)` |
| L7 | `my_pow_one` | `solve_by_sat [mySuccMul, myZeroMul]` | search | time limit at N = 9 | 3601 s (1.00 h) | 9,921,455 clauses (N = 9) | 3.1 GiB |  |
| L7 | `my_pow_one` | `solve_by_sat [mySuccMul, myZeroMul]` | oneshot | proof, N = 11 | 4122 s (1.15 h) | 16,991,970 clauses (N = 11) | 4.9 GiB | `solve_by_sat only [mySuccMul, myZeroMul, myPowSucc, myPowZero, myZeroAdd] (nodes := 11)` |
| L8 | `my_one_pow` | `solve_by_sat [mySuccMul, myZeroMul]` | search | time limit at N = 9 | 3601 s (1.00 h) | 10,461,158 clauses (N = 9) | 3.5 GiB |  |
| L8 | `my_one_pow` | `solve_by_sat [mySuccMul, myZeroMul]` | oneshot | proof, N = 11 | 2069 s (34.5 min) | 17,909,806 clauses (N = 11) | 5.2 GiB | `solve_by_sat only [mySuccMul, myZeroMul, myAddZero, myMulZero, myPowSucc, myPowZero, mySuccAdd, mySuccInj, mySuccNeqZero, myZeroAdd, my_add_right_cancel, my_add_right_eq_zero, my_mul_left_ne_zero, my_one_le_of_ne_zero, my_zero_pow_succ, my_zero_pow_zero] (nodes := 11)` |
| L9 | `my_pow_two` | `solve_by_sat [mySuccMul, myZeroMul]` | search | time limit at N = 9 | 3601 s (1.00 h) | 10,236,395 clauses (N = 9) | 3.3 GiB |  |
| L9 | `my_pow_two` | `solve_by_sat [mySuccMul, myZeroMul]` | oneshot | time limit at N = 11 | 10802 s (3.00 h) | 17,522,986 clauses (N = 11) | 5.1 GiB |  |
| L10 | `my_pow_add` | `solve_by_sat [myAddSucc, myPowSucc, myMulAssoc]` | search | time limit at N = 8 | 3602 s (1.00 h) | 11,782,683 clauses (N = 8) | 3.6 GiB |  |
| L10 | `my_pow_add` | `solve_by_sat [myAddSucc, myPowSucc, myMulAssoc]` | oneshot | time limit at N = 10 | 10802 s (3.00 h) | 21,178,253 clauses (N = 10) | 6.6 GiB |  |
| L11 | `my_mul_pow` | `solve_by_sat [mySuccMul, myZeroMul]` | search | time limit at N = 9 | 3602 s (1.00 h) | 11,696,815 clauses (N = 9) | 3.5 GiB |  |
| L11 | `my_mul_pow` | `solve_by_sat [mySuccMul, myZeroMul]` | oneshot | time limit at N = 11 | 10802 s (3.00 h) | 19,281,866 clauses (N = 11) | 5.6 GiB |  |
| L12 | `my_mul_pow` | `solve_by_sat [myMulComm, myMulAssoc]` | search | time limit at N = 8 | 3602 s (1.00 h) | 12,595,577 clauses (N = 8) | 3.9 GiB |  |
| L12 | `my_mul_pow` | `solve_by_sat [myMulComm, myMulAssoc]` | oneshot | time limit at N = 10 | 10802 s (3.00 h) | 23,371,218 clauses (N = 10) | 7.3 GiB |  |
| L13 | `my_pow_pow` | `solve_by_sat [myPowSucc, myMulSucc, my_pow_add]` | search | time limit at N = 8 | 3602 s (1.00 h) | 11,576,814 clauses (N = 8) | 3.7 GiB |  |
| L13 | `my_pow_pow` | `solve_by_sat [myPowSucc, myMulSucc, my_pow_add]` | oneshot | proof, N = 10 | 1288 s (21.5 min) | 20,810,283 clauses (N = 10) | 6.0 GiB | `solve_by_sat only [myPowSucc, myMulSucc, my_pow_add, myAddZero, myMulZero, myPowZero, mySuccAdd, mySuccInj, mySuccNeqZero, myZeroAdd, my_add_right_cancel, my_add_right_eq_zero, my_mul_left_ne_zero, my_one_le_of_ne_zero, my_zero_pow_succ, my_zero_pow_zero] (nodes := 10)` |
| L14 | `my_add_sq` | `solve_by_sat [myAddAssoc, myAddComm]` | search | proof, N = 7 (minimal) | 517 s (8.6 min) | 9,135,218 clauses (N = 7) | 3.0 GiB | `solve_by_sat only [myAddAssoc, myAddComm] (nodes := 7)` |
| C1 | `my_mul_left_cancel` | `by solve_by_sat` | search | proof, N = 4 (minimal) | 3.0 s | 517,951 clauses (N = 4) | 0.4 GiB | `solve_by_sat only [myMulZero] (nodes := 4)` |
| C2 | `my_mul_left_cancel` | `solve_by_sat [my_mul_eq_zero]` | search | proof, N = 7 (minimal) | 32.0 s | 2,801,609 clauses (N = 7) | 1.0 GiB | `solve_by_sat only [my_mul_eq_zero] (nodes := 7)` |
| C3 | `my_mul_left_cancel` | `by solve_by_sat` | search | proof, N = 3 (minimal) | 2.0 s | 256k clauses (N = 3) | 0.3 GiB | `solve_by_sat only [myMulZero] (nodes := 3)` |
| C4 | `my_mul_left_cancel` | `solve_by_sat [my_mul_eq_zero]` | search | proof, N = 6 (minimal) | 13.0 s | 2,079,537 clauses (N = 6) | 0.9 GiB | `solve_by_sat only [my_mul_eq_zero] (nodes := 6)` |
| C5 | `my_mul_left_cancel` | `by solve_by_sat [myMulSucc]` | search | proof, N = 7 (minimal) | 105 s (1.8 min) | 3,617,426 clauses (N = 7) | 1.5 GiB | `solve_by_sat only [myMulSucc, my_add_right_cancel] (nodes := 7)` |
| C6 | `my_mul_left_cancel` | `solve_by_sat` | search | proof, N = 3 (minimal) | 2.0 s | 303,644 clauses (N = 3) | 0.3 GiB | `solve_by_sat only (nodes := 3)` |
| C7 | `my_mul_left_cancel` | `solve_by_sat! [my_mul_eq_zero]` | search | time limit at N = 9 | 14402 s (4.00 h) | 7,327,069 clauses (N = 9) | 2.6 GiB |  |
| C8 | `my_mul_left_cancel` | `solve_by_sat! [my_mul_eq_zero, myMulSucc]` | search | time limit at N = 9 | 14403 s (4.00 h) | 16,668,006 clauses (N = 9) | 5.2 GiB |  |
| C9 | `my_mul_left_cancel` | `solve_by_sat! [my_mul_eq_zero, myMulSucc]` | search | time limit at N = 9 | 14403 s (4.00 h) | 10,223,247 clauses (N = 9) | 3.4 GiB |  |
| C10 | `my_mul_left_cancel` | `solve_by_sat! [my_mul_eq_zero, myMulSucc]` | search | time limit at N = 9 | 14403 s (4.00 h) | 10,247,397 clauses (N = 9) | 3.5 GiB |  |

## L1, L2, L3 and L5 beside 7.6.5's W1 to W4

W1 to W4 (`eval/m10/fix2/CHAINS.md`) were the same `succ` cases, over `Test1.lean`'s definitions with no tags in scope, each call `solve_by_sat [lemmas] (maxNodes := 14) (timeout := 900)`. Here the owner's tags of `Test2.lean` are in scope.

| goal | lemmas | rewrites by hand | 7.6.5: outcome | 7.6.5: wall | 7.6.5: peak | here | outcome | time | largest SAT problem | peak memory |
| --- | --- | ---: | --- | ---: | ---: | --- | --- | ---: | --- | ---: |
| W1 / L1 | myAddSucc | 4 | proof, N = 9 | 138 s | 1.3 GB | L1 search | proof, N = 9 (minimal) | 544 s (9.1 min) | 4,598,989 clauses (N = 9) | 1.6 GiB |
| W2 / L2 | mySuccMul, myAddSucc, myAddAssoc, myAddComm | 8 | time limit at N = 9 (900.29 s) | 901 s | 2.5 GB | L2 search | time limit at N = 9 | 3602 s (1.00 h) | 10,987,800 clauses (N = 9) | 3.5 GiB |
| | | | | | | L2 oneshot | time limit at N = 11 | 10802 s (3.00 h) | 17,996,076 clauses (N = 11) | 5.4 GiB |
| W3 / L3 | myAddSucc, myMulSucc, myAddAssoc | 5 | time limit at N = 10 (900.29 s) | 901 s | 2.6 GB | L3 search | time limit at N = 9 | 3601 s (1.00 h) | 9,333,413 clauses (N = 9) | 2.9 GiB |
| | | | | | | L3 oneshot | time limit at N = 11 | 10802 s (3.00 h) | 15,789,964 clauses (N = 11) | 4.8 GiB |
| W4 / L5 | myMulSucc, myDistrib | 4 | proof, N = 9 | 186 s | 1.8 GB | L5 search | proof, N = 9 (minimal) | 968 s (16.1 min) | 8,739,673 clauses (N = 9) | 2.8 GiB |

## Per goal

### L1: `myAddAssoc`, the succ case's tactics

Lines 56 to 60 of the theorem (`Test2.lean`) replaced by `solve_by_sat [myAddSucc] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [myAddSucc] (maxNodes := 16) (timeout := 3600)`. End: proof, N = 9 (minimal). Wall time 544 s (9.1 min), peak memory 1.6 GiB, exit status 0.

The call: proof at N = 9, total 534 s (8.9 min). (compiled in 0.00 s: 10 goal positions, 13 clauses; tagged constants (@[solve_by_sat]): 3 in the call, 0 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 1.3k | 8.3k | 0.0 | 0.0 | 0.01 | no proof |
| 2 | 9,062 | 76,396 | 0.0 | 0.1 | 0.09 | no proof |
| 3 | 27,266 | 263,098 | 0.1 | 0.2 | 0.33 | no proof |
| 4 | 53,863 | 548,654 | 0.4 | 0.7 | 1.05 | no proof |
| 5 | 95,290 | 1,004,249 | 0.6 | 4.2 | 4.77 | no proof |
| 6 | 146,133 | 1,571,519 | 0.9 | 11.0 | 11.91 | no proof |
| 7 | 218,303 | 2,393,211 | 1.4 | 58.2 | 59.6 | no proof |
| 8 | 299,035 | 3,316,669 | 1.9 | 313.3 | 315.22 | no proof |
| 9 | 409,980 | 4,598,989 | 3.0 | 138.4 | 141.38 | proof with 9 nodes |

Proof at N = 9, certified minimal (phase 1).

- pinned call: `solve_by_sat only [myAddSucc] (nodes := 9)`
- `exact` term: `exact Eq.trans (congrArg (fun y => myAdd x y) (myAddSucc n y)) (Eq.trans (myAddSucc (myAdd y n) x) (Eq.mpr (congrArg (fun y_1 => (myAdd x (myAdd y n)).succ = y_1) (myAddSucc n (myAdd x y))) (congrArg (fun y => y.succ) ih)))`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 1.0 s)

### L2: `myMulSucc`, the succ case's tactics

Lines 103 to 117 of the theorem (`Test2.lean`) replaced by `solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm] (maxNodes := 16) (timeout := 3600)`. End: time limit at N = 9. Wall time 3602 s (1.00 h), peak memory 3.5 GiB, exit status 1.

The call: time limit at N = 9, total 3600 s (1.00 h). (compiled in 0.00 s: 14 goal positions, 21 clauses; tagged constants (@[solve_by_sat]): 6 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 2.2k | 19.0k | 0.0 | 0.0 | 0.02 | no proof |
| 2 | 16,874 | 191,405 | 0.1 | 0.1 | 0.18 | no proof |
| 3 | 52,408 | 657,532 | 0.4 | 0.3 | 0.7 | no proof |
| 4 | 105,684 | 1,373,603 | 0.8 | 1.4 | 2.18 | no proof |
| 5 | 180,448 | 2,394,381 | 1.3 | 10.8 | 12.14 | no proof |
| 6 | 300,138 | 4,087,366 | 2.2 | 39.7 | 41.87 | no proof |
| 7 | 432,276 | 5,950,148 | 3.2 | 275.5 | 278.68 | no proof |
| 8 | 593,302 | 8,239,234 | 4.5 | 2670.1 | 2674.58 | no proof |
| 9 | 785,223 | 10,987,800 | 6.1 | 584.0 | 590.06 | time limit |

**oneshot:** `solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm] (nodes := 11) (timeout := 10800)`. End: time limit at N = 11. Wall time 10802 s (3.00 h), peak memory 5.4 GiB, exit status 1.

The call: time limit at N = 11, total 10801 s (3.00 h). (compiled in 0.00 s: 14 goal positions, 21 clauses; tagged constants (@[solve_by_sat]): 6 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 11 | 1,269,778 | 17,996,076 | 10.0 | 10790.6 | 10800.63 | time limit |

### L3: `myDistrib`, the succ case's tactics

Lines 130 to 131 of the theorem (`Test2.lean`) replaced by `solve_by_sat [myAddSucc, myMulSucc, myAddAssoc] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [myAddSucc, myMulSucc, myAddAssoc] (maxNodes := 16) (timeout := 3600)`. End: time limit at N = 9. Wall time 3601 s (1.00 h), peak memory 2.9 GiB, exit status 1.

The call: time limit at N = 9, total 3600 s (1.00 h). (compiled in 0.00 s: 13 goal positions, 19 clauses; tagged constants (@[solve_by_sat]): 6 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 2.1k | 17.5k | 0.0 | 0.0 | 0.02 | no proof |
| 2 | 15.1k | 165k | 0.2 | 0.0 | 0.18 | no proof |
| 3 | 46,125 | 562,987 | 0.3 | 0.4 | 0.75 | no proof |
| 4 | 92,090 | 1,172,670 | 0.7 | 0.8 | 1.47 | no proof |
| 5 | 156,295 | 2,040,581 | 1.2 | 5.7 | 6.88 | no proof |
| 6 | 259,187 | 3,479,148 | 1.9 | 18.8 | 20.71 | no proof |
| 7 | 372,140 | 5,060,382 | 2.7 | 89.4 | 92.13 | no proof |
| 8 | 509,522 | 7,002,475 | 3.7 | 467.6 | 471.32 | no proof |
| 9 | 673,001 | 9,333,413 | 5.0 | 3001.9 | 3006.87 | time limit |

**oneshot:** `solve_by_sat [myAddSucc, myMulSucc, myAddAssoc] (nodes := 11) (timeout := 10800)`. End: time limit at N = 11. Wall time 10802 s (3.00 h), peak memory 4.8 GiB, exit status 1.

The call: time limit at N = 11, total 10801 s (3.00 h). (compiled in 0.00 s: 13 goal positions, 19 clauses; tagged constants (@[solve_by_sat]): 6 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 11 | 1,116,713 | 15,789,964 | 8.8 | 10791.8 | 10800.56 | time limit |

### L4: `myRightDistrib`, the theorem's tactics

Lines 134 to 135 of the theorem (`Test2.lean`) replaced by `solve_by_sat [myMulComm, myDistrib] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [myMulComm, myDistrib] (maxNodes := 16) (timeout := 3600)`. End: proof, N = 9 (minimal). Wall time 492 s (8.2 min), peak memory 2.4 GiB, exit status 0.

The call: proof at N = 9, total 462 s (7.7 min). (compiled in 0.00 s: 14 goal positions, 18 clauses; tagged constants (@[solve_by_sat]): 6 in the call, 0 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 1.2k | 9.6k | 0.0 | 0.0 | 0.01 | no proof |
| 2 | 9.2k | 105k | 0.1 | 0.0 | 0.1 | no proof |
| 3 | 28,356 | 381,183 | 0.3 | 0.1 | 0.39 | no proof |
| 4 | 59,146 | 850,830 | 0.5 | 0.5 | 1.01 | no proof |
| 5 | 100,428 | 1,493,471 | 0.8 | 3.6 | 4.44 | no proof |
| 6 | 154,455 | 2,350,343 | 1.3 | 10.8 | 12.1 | no proof |
| 7 | 230,133 | 3,588,487 | 2.0 | 51.6 | 53.59 | no proof |
| 8 | 325,678 | 5,180,277 | 2.7 | 334.3 | 337.01 | no proof |
| 9 | 429,946 | 6,917,720 | 4.2 | 48.9 | 53.1 | proof with 9 nodes |

Proof at N = 9, certified minimal (phase 1).

- pinned call: `solve_by_sat only [myMulComm, myDistrib] (nodes := 9)`
- `exact` term: `exact Eq.trans (myMulComm (myAdd x y) z) (Eq.trans (myDistrib z x y) (Eq.mpr (congrArg (fun y_1 => myAdd (myMul z x) (myMul z y) = y_1) (congrArg (fun y => myAdd (myMul x z) y) (myMulComm y z))) (congrArg (fun y_1 => myAdd y_1 (myMul z y)) (myMulComm z x))))`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 1.0 s)

### L5: `myMulAssoc`, the succ case's tactics

Lines 141 to 142 of the theorem (`Test2.lean`) replaced by `solve_by_sat [myMulSucc, myDistrib] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [myMulSucc, myDistrib] (maxNodes := 16) (timeout := 3600)`. End: proof, N = 9 (minimal). Wall time 968 s (16.1 min), peak memory 2.8 GiB, exit status 0.

The call: proof at N = 9, total 924 s (15.4 min). (compiled in 0.00 s: 14 goal positions, 19 clauses; tagged constants (@[solve_by_sat]): 6 in the call, 0 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 1.8k | 13.9k | 0.0 | 0.0 | 0.02 | no proof |
| 2 | 13.2k | 146k | 0.2 | 0.0 | 0.18 | no proof |
| 3 | 39,009 | 486,935 | 0.3 | 0.3 | 0.6 | no proof |
| 4 | 81,834 | 1,081,324 | 0.7 | 0.9 | 1.57 | no proof |
| 5 | 139,238 | 1,893,039 | 1.1 | 7.1 | 8.16 | no proof |
| 6 | 222,558 | 3,106,647 | 1.7 | 22.1 | 23.79 | no proof |
| 7 | 332,026 | 4,723,163 | 2.4 | 84.2 | 86.62 | no proof |
| 8 | 454,952 | 6,547,875 | 3.6 | 649.9 | 653.49 | no proof |
| 9 | 601,267 | 8,739,673 | 5.3 | 144.0 | 149.28 | proof with 9 nodes |

Proof at N = 9, certified minimal (phase 1).

- pinned call: `solve_by_sat only [myMulSucc, myDistrib] (nodes := 9)`
- `exact` term: `exact Eq.trans (Eq.trans (congrArg (fun y => myMul x y) (myMulSucc y n)) (myDistrib x (myMul y n) y)) (Eq.mpr (congrArg (fun y_1 => myAdd (myMul x (myMul y n)) (myMul x y) = y_1) (myMulSucc (myMul x y) n)) (congrArg (fun y_1 => myAdd y_1 (myMul x y)) ih))`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 1.0 s)

### L6: `my_mul_right_eq_one`, the tactics after `rcases s with ⟨d, hd⟩`

Lines 231 to 234 of the theorem (`Test2.lean`) replaced by `solve_by_sat [mySuccAdd] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [mySuccAdd] (maxNodes := 16) (timeout := 3600)`. End: proof, N = 9 (minimal). Wall time 2509 s (41.8 min), peak memory 2.2 GiB, exit status 0.

The call: proof at N = 9, total 2479 s (41.3 min). (compiled in 0.00 s: 19 goal positions, 24 clauses; tagged constants (@[solve_by_sat]): 9 in the call, 2 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 674 | 4.0k | 0.0 | 0.0 | 0.0 | no proof |
| 2 | 6.6k | 75.3k | 0.1 | 0.0 | 0.09 | no proof |
| 3 | 22,741 | 309,075 | 0.1 | 0.2 | 0.34 | no proof |
| 4 | 47,321 | 685,646 | 0.4 | 0.6 | 1.0 | no proof |
| 5 | 89,155 | 1,373,310 | 0.7 | 3.6 | 4.33 | no proof |
| 6 | 139,029 | 2,200,698 | 1.3 | 20.8 | 22.06 | no proof |
| 7 | 201,954 | 3,262,287 | 1.8 | 169.8 | 171.64 | no proof |
| 8 | 287,940 | 4,764,259 | 2.6 | 1862.1 | 1864.66 | no proof |
| 9 | 382,479 | 6,412,445 | 3.9 | 410.8 | 414.7 | proof with 9 nodes |

Proof at N = 9, certified minimal (phase 1).

- pinned call: `solve_by_sat only [mySuccAdd, mySuccInj, my_add_right_eq_zero] (nodes := 9)`
- `exact` term: `exact congrArg (fun y => y.succ) (my_add_right_eq_zero m d (mySuccInj (myAdd m d) zero (Eq.trans (Eq.symm (Eq.trans hd (mySuccAdd m d))) h)))`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 2.0 s)

### L7: `my_pow_one`, the theorem's tactics

Lines 275 to 277 of the theorem (`Test2.lean`) replaced by `solve_by_sat [mySuccMul, myZeroMul] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [mySuccMul, myZeroMul] (maxNodes := 16) (timeout := 3600)`. End: time limit at N = 9. Wall time 3601 s (1.00 h), peak memory 3.1 GiB, exit status 1.

The call: time limit at N = 9, total 3600 s (1.00 h). (compiled in 0.00 s: 21 goal positions, 30 clauses; tagged constants (@[solve_by_sat]): 14 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 999 | 8.7k | 0.0 | 0.0 | 0.01 | no proof |
| 2 | 9.9k | 138k | 0.2 | 0.0 | 0.18 | no proof |
| 3 | 31,661 | 501,381 | 0.2 | 0.3 | 0.54 | no proof |
| 4 | 67,941 | 1,149,336 | 0.7 | 0.8 | 1.47 | no proof |
| 5 | 122,013 | 2,160,321 | 1.2 | 6.6 | 7.79 | no proof |
| 6 | 189,602 | 3,437,957 | 1.9 | 34.3 | 36.17 | no proof |
| 7 | 283,256 | 5,288,784 | 2.8 | 222.2 | 225.03 | no proof |
| 8 | 389,737 | 7,388,451 | 3.9 | 2159.1 | 2163.0 | no proof |
| 9 | 516,452 | 9,921,455 | 5.2 | 1160.9 | 1166.12 | time limit |

**oneshot:** `solve_by_sat [mySuccMul, myZeroMul] (nodes := 11) (timeout := 10800)`. End: proof, N = 11. Wall time 4122 s (1.15 h), peak memory 4.9 GiB, exit status 0.

The call: proof at N = 11, total 4095 s (1.14 h). (compiled in 0.00 s: 21 goal positions, 30 clauses; tagged constants (@[solve_by_sat]): 14 in the call, 3 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 11 | 858,175 | 16,991,970 | 9.8 | 4085.1 | 4094.92 | proof with 11 nodes |

Proof at N = 11, not certified minimal (phase 1).

- pinned call: `solve_by_sat only [mySuccMul, myZeroMul, myPowSucc, myPowZero, myZeroAdd] (nodes := 11)`
- `exact` term: `exact Eq.trans (Eq.trans (Eq.trans (Eq.trans (myPowSucc a zero) (congrArg (fun y => myMul y a) (myPowZero a))) (mySuccMul zero a)) (congrArg (fun y => myAdd y a) (myZeroMul a))) (myZeroAdd a)`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 2.0 s)

### L8: `my_one_pow`, the succ case's tactics

Lines 284 to 288 of the theorem (`Test2.lean`) replaced by `solve_by_sat [mySuccMul, myZeroMul] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [mySuccMul, myZeroMul] (maxNodes := 16) (timeout := 3600)`. End: time limit at N = 9. Wall time 3601 s (1.00 h), peak memory 3.5 GiB, exit status 1.

The call: time limit at N = 9, total 3600 s (1.00 h). (compiled in 0.00 s: 21 goal positions, 31 clauses; tagged constants (@[solve_by_sat]): 14 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 1.1k | 9.5k | 0.0 | 0.0 | 0.03 | no proof |
| 2 | 10,821 | 147,772 | 0.1 | 0.1 | 0.18 | no proof |
| 3 | 34,303 | 531,663 | 0.4 | 0.2 | 0.55 | no proof |
| 4 | 73,497 | 1,215,667 | 0.7 | 0.7 | 1.43 | no proof |
| 5 | 131,883 | 2,282,055 | 1.2 | 8.0 | 9.25 | no proof |
| 6 | 204,830 | 3,628,913 | 1.9 | 33.1 | 35.0 | no proof |
| 7 | 306,085 | 5,579,952 | 3.1 | 243.9 | 246.96 | no proof |
| 8 | 421,089 | 7,792,432 | 4.2 | 2306.6 | 2310.82 | no proof |
| 9 | 557,971 | 10,461,158 | 5.5 | 990.6 | 996.13 | time limit |

**oneshot:** `solve_by_sat [mySuccMul, myZeroMul] (nodes := 11) (timeout := 10800)`. End: proof, N = 11. Wall time 2069 s (34.5 min), peak memory 5.2 GiB, exit status 0.

The call: proof at N = 11, total 2008 s (33.5 min). (compiled in 0.00 s: 21 goal positions, 31 clauses; tagged constants (@[solve_by_sat]): 14 in the call, 2 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 11 | 927,413 | 17,909,806 | 10.3 | 1997.4 | 2007.73 | proof with 11 nodes |

Proof at N = 11, not certified minimal (phase 1).

- pinned call: `solve_by_sat only [mySuccMul, myZeroMul, myAddZero, myMulZero, myPowSucc, myPowZero, mySuccAdd, mySuccInj, mySuccNeqZero, myZeroAdd, my_add_right_cancel, my_add_right_eq_zero, my_mul_left_ne_zero, my_one_le_of_ne_zero, my_zero_pow_succ, my_zero_pow_zero] (nodes := 11)`
- `exact` term: `exact Eq.trans (Eq.trans (myPowSucc zero.succ n) (congrArg (fun y => myMul y zero.succ) ih)) (Eq.trans (mySuccMul zero zero.succ) (Eq.trans (congrArg (fun y => myAdd y zero.succ) (myZeroMul zero.succ)) (myZeroAdd zero.succ)))`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 2.0 s)

### L9: `my_pow_two`, the theorem's tactics

Lines 291 to 292 of the theorem (`Test2.lean`) replaced by `solve_by_sat [mySuccMul, myZeroMul] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [mySuccMul, myZeroMul] (maxNodes := 16) (timeout := 3600)`. End: time limit at N = 9. Wall time 3601 s (1.00 h), peak memory 3.3 GiB, exit status 1.

The call: time limit at N = 9, total 3600 s (1.00 h). (compiled in 0.00 s: 21 goal positions, 30 clauses; tagged constants (@[solve_by_sat]): 14 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 1.0k | 9.5k | 0.0 | 0.0 | 0.01 | no proof |
| 2 | 10.5k | 144k | 0.2 | 0.0 | 0.18 | no proof |
| 3 | 33,292 | 520,685 | 0.4 | 0.2 | 0.59 | no proof |
| 4 | 71,240 | 1,190,280 | 0.7 | 0.8 | 1.52 | no proof |
| 5 | 127,731 | 2,233,966 | 1.3 | 7.5 | 8.78 | no proof |
| 6 | 198,278 | 3,551,968 | 1.9 | 31.3 | 33.16 | no proof |
| 7 | 296,100 | 5,460,885 | 2.9 | 244.6 | 247.5 | no proof |
| 8 | 407,216 | 7,625,525 | 4.1 | 2317.9 | 2322.0 | no proof |
| 9 | 539,435 | 10,236,395 | 5.4 | 981.2 | 986.58 | time limit |

**oneshot:** `solve_by_sat [mySuccMul, myZeroMul] (nodes := 11) (timeout := 10800)`. End: time limit at N = 11. Wall time 10802 s (3.00 h), peak memory 5.1 GiB, exit status 1.

The call: time limit at N = 11, total 10801 s (3.00 h). (compiled in 0.00 s: 21 goal positions, 30 clauses; tagged constants (@[solve_by_sat]): 14 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 11 | 896,112 | 17,522,986 | 9.2 | 10791.4 | 10800.64 | time limit |

### L10: `my_pow_add`, the succ case's tactics

Lines 298 to 299 of the theorem (`Test2.lean`) replaced by `solve_by_sat [myAddSucc, myPowSucc, myMulAssoc] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [myAddSucc, myPowSucc, myMulAssoc] (maxNodes := 16) (timeout := 3600)`. End: time limit at N = 8. Wall time 3602 s (1.00 h), peak memory 3.6 GiB, exit status 1.

The call: time limit at N = 8, total 3600 s (1.00 h). (compiled in 0.00 s: 21 goal positions, 31 clauses; tagged constants (@[solve_by_sat]): 13 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 2.3k | 20.9k | 0.0 | 0.0 | 0.02 | no proof |
| 2 | 19.0k | 252k | 0.3 | 0.0 | 0.28 | no proof |
| 3 | 59,952 | 899,020 | 0.5 | 0.5 | 0.96 | no proof |
| 4 | 121,539 | 1,903,008 | 1.0 | 2.1 | 3.11 | no proof |
| 5 | 216,100 | 3,519,563 | 1.8 | 12.1 | 13.95 | no proof |
| 6 | 345,043 | 5,788,387 | 3.0 | 54.2 | 57.24 | no proof |
| 7 | 497,148 | 8,474,458 | 4.6 | 376.1 | 380.67 | no proof |
| 8 | 682,097 | 11,782,683 | 6.3 | 3137.9 | 3144.16 | time limit |

**oneshot:** `solve_by_sat [myAddSucc, myPowSucc, myMulAssoc] (nodes := 10) (timeout := 10800)`. End: time limit at N = 10. Wall time 10802 s (3.00 h), peak memory 6.6 GiB, exit status 1.

The call: time limit at N = 10, total 10801 s (3.00 h). (compiled in 0.00 s: 21 goal positions, 31 clauses; tagged constants (@[solve_by_sat]): 13 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 10 | 1,193,196 | 21,178,253 | 11.2 | 10789.5 | 10800.72 | time limit |

### L11: `my_mul_pow`, the zero case's tactics

Lines 303 to 304 of the theorem (`Test2.lean`) replaced by `solve_by_sat [mySuccMul, myZeroMul] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [mySuccMul, myZeroMul] (maxNodes := 16) (timeout := 3600)`. End: time limit at N = 9. Wall time 3602 s (1.00 h), peak memory 3.5 GiB, exit status 1.

The call: time limit at N = 9, total 3600 s (1.00 h). (compiled in 0.00 s: 21 goal positions, 30 clauses; tagged constants (@[solve_by_sat]): 14 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 1.4k | 12.2k | 0.0 | 0.0 | 0.01 | no proof |
| 2 | 12.7k | 173k | 0.2 | 0.0 | 0.18 | no proof |
| 3 | 37,928 | 579,447 | 0.4 | 0.2 | 0.6 | no proof |
| 4 | 83,852 | 1,386,057 | 0.8 | 2.4 | 3.18 | no proof |
| 5 | 144,258 | 2,468,563 | 1.3 | 8.2 | 9.54 | no proof |
| 6 | 231,008 | 4,093,293 | 2.1 | 34.0 | 36.15 | no proof |
| 7 | 343,790 | 6,265,896 | 3.4 | 251.1 | 254.51 | no proof |
| 8 | 471,724 | 8,730,306 | 4.7 | 2283.2 | 2287.87 | no proof |
| 9 | 623,707 | 11,696,815 | 6.2 | 1002.2 | 1008.36 | time limit |

**oneshot:** `solve_by_sat [mySuccMul, myZeroMul] (nodes := 11) (timeout := 10800)`. End: time limit at N = 11. Wall time 10802 s (3.00 h), peak memory 5.6 GiB, exit status 1.

The call: time limit at N = 11, total 10801 s (3.00 h). (compiled in 0.00 s: 21 goal positions, 30 clauses; tagged constants (@[solve_by_sat]): 14 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 11 | 1,005,520 | 19,281,866 | 10.8 | 10789.9 | 10800.7 | time limit |

### L12: `my_mul_pow`, the succ case's tactics after its `rw`

Lines 306 to 307 of the theorem (`Test2.lean`) replaced by `solve_by_sat [myMulComm, myMulAssoc] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [myMulComm, myMulAssoc] (maxNodes := 16) (timeout := 3600)`. End: time limit at N = 8. Wall time 3602 s (1.00 h), peak memory 3.9 GiB, exit status 1.

The call: time limit at N = 8, total 3600 s (1.00 h). (compiled in 0.00 s: 21 goal positions, 31 clauses; tagged constants (@[solve_by_sat]): 14 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 3.2k | 27.7k | 0.0 | 0.0 | 0.03 | no proof |
| 2 | 23,701 | 296,808 | 0.2 | 0.2 | 0.38 | no proof |
| 3 | 69,321 | 976,696 | 0.5 | 1.7 | 2.22 | no proof |
| 4 | 138,990 | 2,052,716 | 1.1 | 7.3 | 8.39 | no proof |
| 5 | 254,954 | 3,949,679 | 2.1 | 29.4 | 31.49 | no proof |
| 6 | 391,915 | 6,204,626 | 3.4 | 252.3 | 255.67 | no proof |
| 7 | 563,425 | 9,069,394 | 4.9 | 1413.0 | 1417.9 | no proof |
| 8 | 771,924 | 12,595,577 | 6.9 | 1877.5 | 1884.37 | time limit |

**oneshot:** `solve_by_sat [myMulComm, myMulAssoc] (nodes := 10) (timeout := 10800)`. End: time limit at N = 10. Wall time 10802 s (3.00 h), peak memory 7.3 GiB, exit status 1.

The call: time limit at N = 10, total 10801 s (3.00 h). (compiled in 0.00 s: 21 goal positions, 31 clauses; tagged constants (@[solve_by_sat]): 14 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 10 | 1,387,527 | 23,371,218 | 12.6 | 10788.2 | 10800.85 | time limit |

### L13: `my_pow_pow`, the succ case's tactics

Lines 313 to 314 of the theorem (`Test2.lean`) replaced by `solve_by_sat [myPowSucc, myMulSucc, my_pow_add] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [myPowSucc, myMulSucc, my_pow_add] (maxNodes := 16) (timeout := 3600)`. End: time limit at N = 8. Wall time 3602 s (1.00 h), peak memory 3.7 GiB, exit status 1.

The call: time limit at N = 8, total 3600 s (1.00 h). (compiled in 0.01 s: 21 goal positions, 31 clauses; tagged constants (@[solve_by_sat]): 13 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 2.2k | 20.3k | 0.0 | 0.0 | 0.02 | no proof |
| 2 | 18,554 | 247,253 | 0.2 | 0.1 | 0.28 | no proof |
| 3 | 58,506 | 882,190 | 0.5 | 0.4 | 0.91 | no proof |
| 4 | 118,660 | 1,868,581 | 1.1 | 3.5 | 4.61 | no proof |
| 5 | 211,047 | 3,456,978 | 1.8 | 17.8 | 19.61 | no proof |
| 6 | 336,901 | 5,686,241 | 3.1 | 86.2 | 89.29 | no proof |
| 7 | 485,393 | 8,325,803 | 4.4 | 492.3 | 496.75 | no proof |
| 8 | 665,914 | 11,576,814 | 6.2 | 2982.7 | 2988.91 | time limit |

**oneshot:** `solve_by_sat [myPowSucc, myMulSucc, my_pow_add] (nodes := 10) (timeout := 10800)`. End: proof, N = 10. Wall time 1288 s (21.5 min), peak memory 6.0 GiB, exit status 0.

The call: proof at N = 10, total 1227 s (20.4 min). (compiled in 0.00 s: 21 goal positions, 31 clauses; tagged constants (@[solve_by_sat]): 13 in the call, 0 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 10 | 1,164,852 | 20,810,283 | 12.3 | 1214.3 | 1226.58 | proof with 10 nodes |

Proof at N = 10, not certified minimal (phase 1).

- pinned call: `solve_by_sat only [myPowSucc, myMulSucc, my_pow_add, myAddZero, myMulZero, myPowZero, mySuccAdd, mySuccInj, mySuccNeqZero, myZeroAdd, my_add_right_cancel, my_add_right_eq_zero, my_mul_left_ne_zero, my_one_le_of_ne_zero, my_zero_pow_succ, my_zero_pow_zero] (nodes := 10)`
- `exact` term: `exact Eq.mpr (congrArg (fun y => myPow (myPow a m) n.succ = y) (Eq.symm (Eq.mpr (congrArg (fun y => myMul (myPow (myPow a m) n) (myPow a m) = y) (Eq.trans (congrArg (fun y => myPow a y) (myMulSucc m n)) (my_pow_add a (myMul m n) m))) (congrArg (fun y => myMul y (myPow a m)) ih)))) (myPowSucc (myPow a m) n)`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 2.0 s)

### L14: `my_add_sq`, the tactics after the four `rw` lines

Lines 322 to 323 of the theorem (`Test2.lean`) replaced by `solve_by_sat [myAddAssoc, myAddComm] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [myAddAssoc, myAddComm] (maxNodes := 16) (timeout := 3600)`. End: proof, N = 7 (minimal). Wall time 517 s (8.6 min), peak memory 3.0 GiB, exit status 0.

The call: proof at N = 7, total 503 s (8.4 min). (compiled in 0.00 s: 21 goal positions, 30 clauses; tagged constants (@[solve_by_sat]): 14 in the call, 0 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 3.0k | 24.6k | 0.0 | 0.0 | 0.03 | no proof |
| 2 | 23,309 | 282,992 | 0.2 | 0.1 | 0.34 | no proof |
| 3 | 68,766 | 940,854 | 0.5 | 1.1 | 1.61 | no proof |
| 4 | 143,443 | 2,080,459 | 1.1 | 7.8 | 8.92 | no proof |
| 5 | 253,598 | 3,823,255 | 2.1 | 32.0 | 34.14 | no proof |
| 6 | 389,800 | 6,011,123 | 3.2 | 271.0 | 274.2 | no proof |
| 7 | 578,087 | 9,135,218 | 5.6 | 178.3 | 183.87 | proof with 7 nodes |

Proof at N = 7, certified minimal (phase 1).

- pinned call: `solve_by_sat only [myAddAssoc, myAddComm] (nodes := 7)`
- `exact` term: `exact Eq.trans (Eq.symm (myAddAssoc (myMul a a) (myMul a b) (myAdd (myMul a b) (myMul b b)))) (congrArg (fun y => myAdd (myMul a a) y) (Eq.mpr (congrArg (fun y => myAdd (myMul a b) (myAdd (myMul a b) (myMul b b)) = y) (myAddComm (myMul b b) (myAdd (myMul a b) (myMul a b)))) (myAddAssoc (myMul a b) (myMul a b) (myMul b b))))`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 2.0 s)

### C1: `my_mul_left_cancel`, `zero` case, `succ d`: the term of `have h'`

Lines 255 to 255 of the theorem (`Test2.lean`, with Q1’s proof) replaced by `by solve_by_sat (maxNodes := 16) (timeout := 3600)`.

**search:** `by solve_by_sat (maxNodes := 16) (timeout := 3600)`. End: proof, N = 4 (minimal). Wall time 3.0 s, peak memory 0.4 GiB, exit status 0.

The call: proof at N = 4, total 0.9 s. (compiled in 0.00 s: 19 goal positions, 23 clauses; tagged constants (@[solve_by_sat]): 10 in the call, 1 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 569 | 3.2k | 0.0 | 0.0 | 0.0 | no proof |
| 2 | 5.2k | 56.0k | 0.1 | 0.0 | 0.06 | no proof |
| 3 | 17,615 | 232,488 | 0.2 | 0.1 | 0.28 | no proof |
| 4 | 36,389 | 517,951 | 0.3 | 0.2 | 0.53 | proof with 4 nodes |

Proof at N = 4, certified minimal (phase 1).

- pinned call: `solve_by_sat only [myMulZero] (nodes := 4)`
- `exact` term: `exact Eq.trans (Eq.symm h) (myMulZero a)`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 2.0 s)

### C2: `my_mul_left_cancel`, `zero` case, `succ d`: the `cases …` block after `have h'`

Lines 256 to 258 of the theorem (`Test2.lean`, with Q1’s proof) replaced by `solve_by_sat [my_mul_eq_zero] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [my_mul_eq_zero] (maxNodes := 16) (timeout := 3600)`. End: proof, N = 7 (minimal). Wall time 32.0 s, peak memory 1.0 GiB, exit status 0.

The call: proof at N = 7, total 30.5 s. (compiled in 0.00 s: 21 goal positions, 28 clauses; tagged constants (@[solve_by_sat]): 10 in the call, 0 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 590 | 3.4k | 0.0 | 0.0 | 0.0 | no proof |
| 2 | 5,781 | 62,445 | 0.0 | 0.1 | 0.09 | no proof |
| 3 | 19,606 | 257,085 | 0.2 | 0.1 | 0.28 | no proof |
| 4 | 40,821 | 579,854 | 0.3 | 0.4 | 0.75 | no proof |
| 5 | 76,947 | 1,170,882 | 0.7 | 5.2 | 5.93 | no proof |
| 6 | 119,872 | 1,884,624 | 1.1 | 19.3 | 20.38 | no proof |
| 7 | 173,972 | 2,801,609 | 1.6 | 1.4 | 3.05 | proof with 7 nodes |

Proof at N = 7, certified minimal (phase 1).

- pinned call: `solve_by_sat only [my_mul_eq_zero] (nodes := 7)`
- `exact` term: `exact Or.elim (my_mul_eq_zero a d.succ h') (fun x => False.elim (ha x)) fun x => Eq.symm x`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 2.0 s)

### C3: `my_mul_left_cancel`, `succ n` case, `zero`: the term of `have h'`

Lines 262 to 262 of the theorem (`Test2.lean`, with Q1’s proof) replaced by `by solve_by_sat (maxNodes := 16) (timeout := 3600)`.

**search:** `by solve_by_sat (maxNodes := 16) (timeout := 3600)`. End: proof, N = 3 (minimal). Wall time 2.0 s, peak memory 0.3 GiB, exit status 0.

The call: proof at N = 3, total 0.4 s. (compiled in 0.00 s: 20 goal positions, 24 clauses; tagged constants (@[solve_by_sat]): 10 in the call, 1 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 571 | 3.2k | 0.0 | 0.0 | 0.0 | no proof |
| 2 | 5.6k | 61.1k | 0.1 | 0.0 | 0.09 | no proof |
| 3 | 19.3k | 256k | 0.3 | 0.0 | 0.3 | proof with 3 nodes |

Proof at N = 3, certified minimal (phase 1).

- pinned call: `solve_by_sat only [myMulZero] (nodes := 3)`
- `exact` term: `exact Eq.trans h (myMulZero a)`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 2.0 s)

### C4: `my_mul_left_cancel`, `succ n` case, `zero`: the `cases …` block after `have h'`

Lines 263 to 265 of the theorem (`Test2.lean`, with Q1’s proof) replaced by `solve_by_sat [my_mul_eq_zero] (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat [my_mul_eq_zero] (maxNodes := 16) (timeout := 3600)`. End: proof, N = 6 (minimal). Wall time 13.0 s, peak memory 0.9 GiB, exit status 0.

The call: proof at N = 6, total 11.3 s. (compiled in 0.00 s: 22 goal positions, 29 clauses; tagged constants (@[solve_by_sat]): 10 in the call, 0 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 592 | 3.3k | 0.0 | 0.0 | 0.0 | no proof |
| 2 | 6,244 | 67,849 | 0.0 | 0.1 | 0.09 | no proof |
| 3 | 21,462 | 282,438 | 0.1 | 0.2 | 0.34 | no proof |
| 4 | 44,960 | 638,859 | 0.4 | 0.8 | 1.25 | no proof |
| 5 | 85,081 | 1,291,244 | 0.6 | 6.5 | 7.09 | no proof |
| 6 | 132,859 | 2,079,537 | 1.3 | 1.2 | 2.53 | proof with 6 nodes |

Proof at N = 6, certified minimal (phase 1).

- pinned call: `solve_by_sat only [my_mul_eq_zero] (nodes := 6)`
- `exact` term: `exact Or.elim (my_mul_eq_zero a n.succ h') (fun x => False.elim (ha x)) fun x => x`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 2.0 s)

### C5: `my_mul_left_cancel`, `succ n` case, `succ d`: the term of `have h'`

Lines 267 to 269 of the theorem (`Test2.lean`, with Q1’s proof) replaced by `by solve_by_sat [myMulSucc] (maxNodes := 16) (timeout := 3600)`.

**search:** `by solve_by_sat [myMulSucc] (maxNodes := 16) (timeout := 3600)`. End: proof, N = 7 (minimal). Wall time 105 s (1.8 min), peak memory 1.5 GiB, exit status 0.

The call: proof at N = 7, total 93 s (1.6 min). (compiled in 0.00 s: 20 goal positions, 25 clauses; tagged constants (@[solve_by_sat]): 10 in the call, 1 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 891 | 6.1k | 0.0 | 0.0 | 0.01 | no proof |
| 2 | 7,901 | 89,112 | 0.0 | 0.1 | 0.13 | no proof |
| 3 | 26,511 | 351,735 | 0.2 | 0.3 | 0.54 | no proof |
| 4 | 57,073 | 811,902 | 0.5 | 2.4 | 2.86 | no proof |
| 5 | 102,966 | 1,533,653 | 1.0 | 7.8 | 8.75 | no proof |
| 6 | 160,162 | 2,447,263 | 1.4 | 36.2 | 37.61 | no proof |
| 7 | 232,279 | 3,617,426 | 2.1 | 41.0 | 43.1 | proof with 7 nodes |

Proof at N = 7, certified minimal (phase 1).

- pinned call: `solve_by_sat only [myMulSucc, my_add_right_cancel] (nodes := 7)`
- `exact` term: `exact my_add_right_cancel (myMul a n) (myMul a d) a (Eq.trans (Eq.symm (myMulSucc a n)) (Eq.trans h (myMulSucc a d)))`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 2.0 s)

### C6: `my_mul_left_cancel`, `succ n` case, `succ d`: the final `exact`

Lines 270 to 270 of the theorem (`Test2.lean`, with Q1’s proof) replaced by `solve_by_sat (maxNodes := 16) (timeout := 3600)`.

**search:** `solve_by_sat (maxNodes := 16) (timeout := 3600)`. End: proof, N = 3 (minimal). Wall time 2.0 s, peak memory 0.3 GiB, exit status 0.

The call: proof at N = 3, total 0.5 s. (compiled in 0.00 s: 20 goal positions, 25 clauses; tagged constants (@[solve_by_sat]): 10 in the call, 0 used by the proof.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 746 | 4.4k | 0.0 | 0.0 | 0.01 | no proof |
| 2 | 6.8k | 74.6k | 0.1 | 0.0 | 0.09 | no proof |
| 3 | 23,335 | 303,644 | 0.3 | 0.1 | 0.36 | proof with 3 nodes |

Proof at N = 3, certified minimal (phase 1).

- pinned call: `solve_by_sat only (nodes := 3)`
- `exact` term: `exact congrArg (fun y => y.succ) (ih d h')`
- pasted in place of the call, the file compiles (`lake lean`, exit status 0, 2.0 s)

### C7: `my_mul_left_cancel`, the `zero` case's tactics

Lines 252 to 258 of the theorem (`Test2.lean`, with Q1’s proof) replaced by `solve_by_sat! [my_mul_eq_zero] (maxNodes := 16) (timeout := 7200)`.

**search:** `solve_by_sat! [my_mul_eq_zero] (maxNodes := 16) (timeout := 7200)`. End: time limit at N = 9. Wall time 14402 s (4.00 h), peak memory 2.6 GiB, exit status 1.

Phase 1 of `solve_by_sat!`: time limit at N = 9, total 7200 s (2.00 h). (compiled in 0.00 s: 21 goal positions, 27 clauses; tagged constants (@[solve_by_sat]): 10 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 463 | 2.5k | 0.0 | 0.0 | 0.0 | no proof |
| 2 | 4.6k | 51.4k | 0.1 | 0.0 | 0.06 | no proof |
| 3 | 15,919 | 216,863 | 0.1 | 0.1 | 0.23 | no proof |
| 4 | 33,109 | 493,268 | 0.2 | 0.5 | 0.74 | no proof |
| 5 | 60,044 | 953,885 | 0.6 | 3.4 | 3.97 | no proof |
| 6 | 96,862 | 1,612,637 | 0.9 | 14.2 | 15.11 | no proof |
| 7 | 140,465 | 2,400,746 | 1.4 | 127.2 | 128.55 | no proof |
| 8 | 193,680 | 3,379,827 | 1.8 | 1526.8 | 1528.59 | no proof |
| 9 | 257,158 | 4,565,735 | 2.5 | 5520.4 | 5522.88 | time limit |

Phase 2 of `solve_by_sat!`: time limit at N = 9, total 7200 s (2.00 h). (compiled in 0.00 s: 25 goal positions, 33 clauses; tagged constants (@[solve_by_sat]): 10 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 479 | 2.5k | 0.0 | 0.0 | 0.0 | no proof |
| 2 | 5,900 | 67,977 | 0.0 | 0.1 | 0.09 | no proof |
| 3 | 21,252 | 294,265 | 0.2 | 0.1 | 0.29 | no proof |
| 4 | 46,634 | 692,521 | 0.4 | 0.8 | 1.25 | no proof |
| 5 | 90,699 | 1,436,141 | 0.8 | 6.0 | 6.84 | no proof |
| 6 | 144,299 | 2,349,943 | 1.3 | 21.3 | 22.56 | no proof |
| 7 | 212,534 | 3,532,039 | 1.9 | 175.5 | 177.45 | no proof |
| 8 | 306,044 | 5,208,665 | 2.8 | 1891.1 | 1893.91 | no proof |
| 9 | 422,468 | 7,327,069 | 4.1 | 5093.8 | 5097.85 | time limit |

### C8: `my_mul_left_cancel`, the `succ n ih` case's tactics

Lines 260 to 270 of the theorem (`Test2.lean`, with Q1’s proof) replaced by `solve_by_sat! [my_mul_eq_zero, myMulSucc] (maxNodes := 16) (timeout := 7200)`.

**search:** `solve_by_sat! [my_mul_eq_zero, myMulSucc] (maxNodes := 16) (timeout := 7200)`. End: time limit at N = 9. Wall time 14403 s (4.00 h), peak memory 5.2 GiB, exit status 1.

Phase 1 of `solve_by_sat!`: time limit at N = 9, total 7200 s (2.00 h). (compiled in 0.00 s: 22 goal positions, 29 clauses; tagged constants (@[solve_by_sat]): 10 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 759 | 5.0k | 0.0 | 0.0 | 0.01 | no proof |
| 2 | 7,374 | 84,291 | 0.0 | 0.1 | 0.09 | no proof |
| 3 | 24,914 | 337,928 | 0.3 | 0.1 | 0.39 | no proof |
| 4 | 54,070 | 794,572 | 0.4 | 0.7 | 1.11 | no proof |
| 5 | 97,906 | 1,514,299 | 0.8 | 5.4 | 6.25 | no proof |
| 6 | 152,641 | 2,429,277 | 1.3 | 20.8 | 22.07 | no proof |
| 7 | 221,675 | 3,603,515 | 1.9 | 145.8 | 147.66 | no proof |
| 8 | 316,151 | 5,265,197 | 3.0 | 1542.6 | 1545.56 | no proof |
| 9 | 419,851 | 7,088,871 | 3.7 | 5473.4 | 5477.11 | time limit |

Phase 2 of `solve_by_sat!`: time limit at N = 9, total 7201 s (2.00 h). (compiled in 0.01 s: 31 goal positions, 43 clauses; tagged constants (@[solve_by_sat]): 10 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 797 | 5.1k | 0.0 | 0.0 | 0.01 | no proof |
| 2 | 9.9k | 117k | 0.1 | 0.0 | 0.13 | no proof |
| 3 | 41,174 | 545,109 | 0.4 | 0.2 | 0.6 | no proof |
| 4 | 104,197 | 1,431,535 | 0.7 | 1.7 | 2.44 | no proof |
| 5 | 212,496 | 2,959,094 | 1.7 | 10.3 | 11.96 | no proof |
| 6 | 360,651 | 5,045,987 | 2.7 | 52.0 | 54.74 | no proof |
| 7 | 555,397 | 7,793,338 | 4.1 | 285.7 | 289.83 | no proof |
| 8 | 828,335 | 11,698,782 | 6.2 | 2604.1 | 2610.31 | no proof |
| 9 | 1,173,643 | 16,668,006 | 8.9 | 4221.6 | 4230.55 | time limit |

### C9: `my_mul_left_cancel`, the theorem's tactics

Lines 250 to 270 of the theorem (`Test2.lean`, with Q1’s proof) replaced by `solve_by_sat! [my_mul_eq_zero, myMulSucc] (maxNodes := 16) (timeout := 7200)`.

**search:** `solve_by_sat! [my_mul_eq_zero, myMulSucc] (maxNodes := 16) (timeout := 7200)`. End: time limit at N = 9. Wall time 14403 s (4.00 h), peak memory 3.4 GiB, exit status 1.

Phase 1 of `solve_by_sat!`: time limit at N = 9, total 7200 s (2.00 h). (compiled in 0.00 s: 21 goal positions, 28 clauses; tagged constants (@[solve_by_sat]): 10 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 667 | 4.5k | 0.0 | 0.0 | 0.0 | no proof |
| 2 | 6.1k | 72.2k | 0.1 | 0.0 | 0.09 | no proof |
| 3 | 20,646 | 288,613 | 0.1 | 0.2 | 0.34 | no proof |
| 4 | 42,799 | 643,969 | 0.4 | 0.8 | 1.2 | no proof |
| 5 | 80,322 | 1,292,485 | 0.8 | 6.1 | 6.94 | no proof |
| 6 | 124,930 | 2,073,386 | 1.2 | 20.5 | 21.71 | no proof |
| 7 | 181,093 | 3,075,419 | 1.7 | 147.8 | 149.5 | no proof |
| 8 | 249,642 | 4,318,528 | 2.2 | 1310.3 | 1312.55 | no proof |
| 9 | 341,762 | 6,048,817 | 3.3 | 5704.6 | 5707.88 | time limit |

Phase 2 of `solve_by_sat!`: time limit at N = 9, total 7200 s (2.00 h). (compiled in 0.00 s: 28 goal positions, 38 clauses; tagged constants (@[solve_by_sat]): 10 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 693 | 4.6k | 0.0 | 0.0 | 0.0 | no proof |
| 2 | 7.9k | 96.2k | 0.1 | 0.0 | 0.1 | no proof |
| 3 | 29,158 | 406,475 | 0.2 | 0.2 | 0.44 | no proof |
| 4 | 67,479 | 1,000,317 | 0.6 | 0.7 | 1.27 | no proof |
| 5 | 127,593 | 1,983,940 | 1.1 | 5.1 | 6.21 | no proof |
| 6 | 204,358 | 3,260,250 | 1.7 | 28.8 | 30.51 | no proof |
| 7 | 312,730 | 5,119,511 | 2.8 | 194.5 | 197.26 | no proof |
| 8 | 437,306 | 7,258,529 | 3.8 | 1696.7 | 1700.53 | no proof |
| 9 | 605,451 | 10,223,247 | 5.3 | 5258.7 | 5264.04 | time limit |

### C10: `my_mul_left_cancel`, the theorem's tactics, with the statement `(a : ℕ) (ha : a ≠ zero) : ∀ b c, myMul a b = myMul a c → b = c`

Lines 250 to 270 of the theorem (`Test2.lean`, with Q1’s proof) replaced by `solve_by_sat! [my_mul_eq_zero, myMulSucc] (maxNodes := 16) (timeout := 7200)`.

**search:** `solve_by_sat! [my_mul_eq_zero, myMulSucc] (maxNodes := 16) (timeout := 7200)`. End: time limit at N = 9. Wall time 14403 s (4.00 h), peak memory 3.5 GiB, exit status 1.

Phase 1 of `solve_by_sat!`: time limit at N = 9, total 7200 s (2.00 h). (compiled in 0.00 s: 21 goal positions, 28 clauses; tagged constants (@[solve_by_sat]): 10 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 667 | 4.5k | 0.0 | 0.0 | 0.0 | no proof |
| 2 | 6,179 | 72,257 | 0.0 | 0.1 | 0.09 | no proof |
| 3 | 20,646 | 288,613 | 0.1 | 0.2 | 0.33 | no proof |
| 4 | 42,799 | 643,969 | 0.4 | 0.8 | 1.2 | no proof |
| 5 | 80,322 | 1,292,485 | 0.7 | 6.2 | 6.94 | no proof |
| 6 | 124,930 | 2,073,386 | 1.1 | 20.5 | 21.65 | no proof |
| 7 | 181,093 | 3,075,419 | 1.8 | 147.0 | 148.75 | no proof |
| 8 | 249,642 | 4,318,528 | 2.3 | 1285.6 | 1287.92 | no proof |
| 9 | 341,762 | 6,048,817 | 3.2 | 5730.1 | 5733.31 | time limit |

Phase 2 of `solve_by_sat!`: time limit at N = 9, total 7200 s (2.00 h). (compiled in 0.00 s: 26 goal positions, 36 clauses; tagged constants (@[solve_by_sat]): 10 in the call.)

| N | variables | clauses | encoding (s) | solving (s) | step (s) | answer |
| ---: | ---: | ---: | ---: | ---: | ---: | --- |
| 1 | 689 | 4.6k | 0.0 | 0.0 | 0.01 | no proof |
| 2 | 7.9k | 96.1k | 0.1 | 0.0 | 0.09 | no proof |
| 3 | 29,343 | 410,644 | 0.2 | 0.2 | 0.44 | no proof |
| 4 | 67,925 | 1,014,293 | 0.5 | 2.0 | 2.52 | no proof |
| 5 | 128,093 | 2,001,290 | 1.1 | 5.2 | 6.31 | no proof |
| 6 | 204,948 | 3,279,208 | 1.8 | 25.1 | 26.86 | no proof |
| 7 | 313,416 | 5,140,741 | 2.8 | 216.4 | 219.23 | no proof |
| 8 | 438,082 | 7,280,913 | 3.8 | 1753.1 | 1756.92 | no proof |
| 9 | 606,323 | 10,247,397 | 5.5 | 5182.5 | 5187.97 | time limit |
