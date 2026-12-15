# Can one call find a chain of four or five rewrites? (10d-fix-2, M10_PLAN 7.6.5)

Written by `eval/m10/fix2/chains_report.py` from `eval/m10/fix2/chains/` (`chains_run.py`); do not edit.

The goals are in `eval/m10/fix2/Chains.lean`: the definitions and lemmas of the owner's `eval/m10/owner/Test1.lean`, and group W, the `succ` cases of four of the owner's theorems, each with its induction hypothesis `ih` as a hypothesis (checked in the file to be the owner's `succ` case, with the same `ih`). Each call is `solve_by_sat [lemmas] (maxNodes := 14) (timeout := 900)` with the other options at their defaults, run alone (`lake lean`, compiled) under the 24 GB cap, one at a time, on the milestone 10 machine (Intel Core i5-10400, 31 GiB). The peak is the cap's `memory.peak`: every process of the run, Lean and its solvers (pages charged to the scope); the peak RSS is that of the largest process (`Test/memrun.py`), shared file pages included.

| goal | theorem | lemmas | rewrites by hand | outcome | wall (s) | memory.peak (GB) | peak RSS (GB) |
| --- | --- | --- | ---: | --- | ---: | ---: | ---: |
| W1 | `myAddAssoc`, succ case | myAddSucc | 4 | proof, N = 9 | 138 | 1.3 | 2.0 |
| W2 | `myMulSucc`, succ case | mySuccMul, myAddSucc, myAddAssoc, myAddComm | 8 | time limit at N = 9 (900.29 s) | 901 | 2.5 | 2.3 |
| W3 | `myDistrib`, succ case | myAddSucc, myMulSucc, myAddAssoc | 5 | time limit at N = 10 (900.29 s) | 901 | 2.6 | 2.4 |
| W4 | `myMulAssoc`, succ case | myMulSucc, myDistrib | 4 | proof, N = 9 | 186 | 1.8 | 2.2 |

## W1: `myAddAssoc`, succ case

By hand: `rw [myAddSucc, myAddSucc, myAddSucc, ih] (the owner's chain; finding 3's call)`.

Per N (the feedback lines, as the call wrote them while it ran):

| N | variables | clauses |
| ---: | ---: | ---: |
| 1 | 869 | 4.2k |
| 2 | 5.7k | 43.8k |
| 3 | 17.2k | 160k |
| 4 | 33.9k | 341k |
| 5 | 57.1k | 602k |
| 6 | 91.4k | 996k |
| 7 | 136k | 1.5M |
| 8 | 186k | 2.1M |
| 9 | 246k | 2.8M |

Lean's messages (the summary):

```text
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _y

Note: This linter can be disabled with `set_option linter.unusedVariables false`
Try these:
  [apply] solve_by_sat [myAddSucc] (nodes := 9)
  [apply] exact Eq.trans (congrArg (fun y => myAdd x y) (myAddSucc n y)) (Eq.trans (myAddSucc (myAdd y n) x) (Eq.mpr (congrArg (fun y_1 => (myAdd x (myAdd y n)).succ = y_1) (myAddSucc n (myAdd x y))) (congrArg (fun y => y.succ) ih)))
solve_by_sat: summary (N search up to maxNodes = 14, time limit 900 s):
  compiled in 0.00 s: 10 goal positions, 10 clauses
  N = 1: 869 variables, 4.2k clauses, 0.02 s, no proof
  N = 2: 5.7k variables, 43.8k clauses, 0.07 s, no proof
  N = 3: 17.2k variables, 160k clauses, 0.29 s, no proof
  N = 4: 33.9k variables, 341k clauses, 0.55 s, no proof
  N = 5: 57.1k variables, 602k clauses, 2.01 s, no proof
  N = 6: 91.4k variables, 996k clauses, 6.24 s, no proof
  N = 7: 136k variables, 1.5M clauses, 18.18 s, no proof
  N = 8: 186k variables, 2.1M clauses, 101.78 s, no proof
  N = 9: 246k variables, 2.8M clauses, 8.33 s, proof with 9 nodes
  the proof is minimal: no proof with fewer than 9 nodes exists in the class
  total 137.49 s
```

## W2: `myMulSucc`, succ case

By hand: `mySuccMul twice, myAddSucc twice, ← myAddAssoc, myAddComm y n, myAddAssoc, ih (finding 4's second example)`.

Per N (the feedback lines, as the call wrote them while it ran):

| N | variables | clauses |
| ---: | ---: | ---: |
| 1 | 1.4k | 10.1k |
| 2 | 11.1k | 115k |
| 3 | 32.4k | 383k |
| 4 | 67.4k | 850k |
| 5 | 114k | 1.4M |
| 6 | 182k | 2.4M |
| 7 | 262k | 3.5M |
| 8 | 372k | 5.1M |
| 9 | 492k | 6.8M |

Lean's messages (the summary):

```text
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _y

Note: This linter can be disabled with `set_option linter.unusedVariables false`
error: solve_by_sat: no proof with at most 8 nodes; stopped at N = 9 after 900.29 s
The time limit of 900 s was reached: allow more time with `(timeout := s)` in the call or `set_option solve_by_sat.timeout s` (0: no limit).
solve_by_sat: summary (N search up to maxNodes = 14, time limit 900 s):
  compiled in 0.00 s: 12 goal positions, 15 clauses
  N = 1: 1.4k variables, 10.1k clauses, 0.02 s, no proof
  N = 2: 11.1k variables, 115k clauses, 0.13 s, no proof
  N = 3: 32.4k variables, 383k clauses, 0.39 s, no proof
  N = 4: 67.4k variables, 850k clauses, 1.02 s, no proof
  N = 5: 114k variables, 1.4M clauses, 4.10 s, no proof
  N = 6: 182k variables, 2.4M clauses, 15.82 s, no proof
  N = 7: 262k variables, 3.5M clauses, 66.69 s, no proof
  N = 8: 372k variables, 5.1M clauses, 370.12 s, no proof
  N = 9: 492k variables, 6.8M clauses, 441.94 s, stopped by the time limit
  total 900.29 s
```

## W3: `myDistrib`, succ case

By hand: `rw [myAddSucc, myMulSucc, myMulSucc, ih, myAddAssoc] (finding 3, 15 December)`.

Per N (the feedback lines, as the call wrote them while it ran):

| N | variables | clauses |
| ---: | ---: | ---: |
| 1 | 1.4k | 9.0k |
| 2 | 9.9k | 96.4k |
| 3 | 28.1k | 317k |
| 4 | 58.0k | 701k |
| 5 | 97.6k | 1.2M |
| 6 | 155k | 2.0M |
| 7 | 222k | 2.9M |
| 8 | 315k | 4.2M |
| 9 | 415k | 5.6M |
| 10 | 532k | 7.3M |

Lean's messages (the summary):

```text
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _y

Note: This linter can be disabled with `set_option linter.unusedVariables false`
error: solve_by_sat: no proof with at most 9 nodes; stopped at N = 10 after 900.29 s
The time limit of 900 s was reached: allow more time with `(timeout := s)` in the call or `set_option solve_by_sat.timeout s` (0: no limit).
solve_by_sat: summary (N search up to maxNodes = 14, time limit 900 s):
  compiled in 0.00 s: 11 goal positions, 13 clauses
  N = 1: 1.4k variables, 9.0k clauses, 0.02 s, no proof
  N = 2: 9.9k variables, 96.4k clauses, 0.13 s, no proof
  N = 3: 28.1k variables, 317k clauses, 0.29 s, no proof
  N = 4: 58.0k variables, 701k clauses, 0.96 s, no proof
  N = 5: 97.6k variables, 1.2M clauses, 4.35 s, no proof
  N = 6: 155k variables, 2.0M clauses, 6.53 s, no proof
  N = 7: 222k variables, 2.9M clauses, 13.55 s, no proof
  N = 8: 315k variables, 4.2M clauses, 43.49 s, no proof
  N = 9: 415k variables, 5.6M clauses, 161.98 s, no proof
  N = 10: 532k variables, 7.3M clauses, 668.94 s, stopped by the time limit
  total 900.29 s
```

## W4: `myMulAssoc`, succ case

By hand: `rw [myMulSucc, myMulSucc, myDistrib, ih] (finding 3, 15 December)`.

Per N (the feedback lines, as the call wrote them while it ran):

| N | variables | clauses |
| ---: | ---: | ---: |
| 1 | 1.2k | 7.1k |
| 2 | 8.3k | 75.7k |
| 3 | 25.3k | 271k |
| 4 | 50.2k | 575k |
| 5 | 88.7k | 1.0M |
| 6 | 141k | 1.7M |
| 7 | 203k | 2.5M |
| 8 | 278k | 3.5M |
| 9 | 381k | 4.9M |

Lean's messages (the summary):

```text
Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _y

Note: This linter can be disabled with `set_option linter.unusedVariables false`
Try these:
  [apply] solve_by_sat [myMulSucc, myDistrib] (nodes := 9)
  [apply] exact Eq.trans (congrArg (fun y => myMul x y) (myMulSucc y n)) (Eq.trans (myDistrib x (myMul y n) y) (Eq.mpr (congrArg (fun y_1 => myAdd (myMul x (myMul y n)) (myMul x y) = y_1) (myMulSucc (myMul x y) n)) (congrArg (fun y_1 => myAdd y_1 (myMul x y)) ih)))
solve_by_sat: summary (N search up to maxNodes = 14, time limit 900 s):
  compiled in 0.00 s: 11 goal positions, 12 clauses
  N = 1: 1.2k variables, 7.1k clauses, 0.02 s, no proof
  N = 2: 8.3k variables, 75.7k clauses, 0.10 s, no proof
  N = 3: 25.3k variables, 271k clauses, 0.34 s, no proof
  N = 4: 50.2k variables, 575k clauses, 0.81 s, no proof
  N = 5: 88.7k variables, 1.0M clauses, 3.73 s, no proof
  N = 6: 141k variables, 1.7M clauses, 10.67 s, no proof
  N = 7: 203k variables, 2.5M clauses, 38.46 s, no proof
  N = 8: 278k variables, 3.5M clauses, 88.61 s, no proof
  N = 9: 381k variables, 4.9M clauses, 42.48 s, proof with 9 nodes
  the proof is minimal: no proof with fewer than 9 nodes exists in the class
  total 185.26 s
```
