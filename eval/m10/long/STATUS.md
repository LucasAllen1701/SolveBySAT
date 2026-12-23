# Long runs (10d-fix-4, M10_PLAN 7.8.2): status

Updated 2026-12-24 08:12:55. Goals done: 24 of 24. Time so far: 46.54 h (the runs and the checks of the `exact` terms). Disk free: 40 GB.

**The runs are complete.**

| goal | phase | call | end | N | time | peak memory | proof |
| --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | search | `solve_by_sat [myAddSucc] (maxNodes := 16) (timeout := 3600)` | proof | 9 | 9.1 min | 1.6 GiB | N = 9, minimal; exact term compiles |
| L2 | search | `solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm] (maxNodes := 16) (timeout := 3600)` | time limit | 9 | 1.00 h | 3.5 GiB |  |
| L2 | oneshot | `solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm] (nodes := 11) (timeout := 10800)` | time limit | 11 | 3.00 h | 5.4 GiB |  |
| L3 | search | `solve_by_sat [myAddSucc, myMulSucc, myAddAssoc] (maxNodes := 16) (timeout := 3600)` | time limit | 9 | 1.00 h | 2.9 GiB |  |
| L3 | oneshot | `solve_by_sat [myAddSucc, myMulSucc, myAddAssoc] (nodes := 11) (timeout := 10800)` | time limit | 11 | 3.00 h | 4.8 GiB |  |
| L4 | search | `solve_by_sat [myMulComm, myDistrib] (maxNodes := 16) (timeout := 3600)` | proof | 9 | 8.2 min | 2.4 GiB | N = 9, minimal; exact term compiles |
| L5 | search | `solve_by_sat [myMulSucc, myDistrib] (maxNodes := 16) (timeout := 3600)` | proof | 9 | 16.1 min | 2.8 GiB | N = 9, minimal; exact term compiles |
| L6 | search | `solve_by_sat [mySuccAdd] (maxNodes := 16) (timeout := 3600)` | proof | 9 | 41.8 min | 2.2 GiB | N = 9, minimal; exact term compiles |
| L7 | search | `solve_by_sat [mySuccMul, myZeroMul] (maxNodes := 16) (timeout := 3600)` | time limit | 9 | 1.00 h | 3.1 GiB |  |
| L7 | oneshot | `solve_by_sat [mySuccMul, myZeroMul] (nodes := 11) (timeout := 10800)` | proof | 11 | 1.15 h | 4.9 GiB | N = 11; exact term compiles |
| L8 | search | `solve_by_sat [mySuccMul, myZeroMul] (maxNodes := 16) (timeout := 3600)` | time limit | 9 | 1.00 h | 3.5 GiB |  |
| L8 | oneshot | `solve_by_sat [mySuccMul, myZeroMul] (nodes := 11) (timeout := 10800)` | proof | 11 | 34.5 min | 5.2 GiB | N = 11; exact term compiles |
| L9 | search | `solve_by_sat [mySuccMul, myZeroMul] (maxNodes := 16) (timeout := 3600)` | time limit | 9 | 1.00 h | 3.3 GiB |  |
| L9 | oneshot | `solve_by_sat [mySuccMul, myZeroMul] (nodes := 11) (timeout := 10800)` | time limit | 11 | 3.00 h | 5.1 GiB |  |
| L10 | search | `solve_by_sat [myAddSucc, myPowSucc, myMulAssoc] (maxNodes := 16) (timeout := 3600)` | time limit | 8 | 1.00 h | 3.6 GiB |  |
| L10 | oneshot | `solve_by_sat [myAddSucc, myPowSucc, myMulAssoc] (nodes := 10) (timeout := 10800)` | time limit | 10 | 3.00 h | 6.6 GiB |  |
| L11 | search | `solve_by_sat [mySuccMul, myZeroMul] (maxNodes := 16) (timeout := 3600)` | time limit | 9 | 1.00 h | 3.5 GiB |  |
| L11 | oneshot | `solve_by_sat [mySuccMul, myZeroMul] (nodes := 11) (timeout := 10800)` | time limit | 11 | 3.00 h | 5.6 GiB |  |
| L12 | search | `solve_by_sat [myMulComm, myMulAssoc] (maxNodes := 16) (timeout := 3600)` | time limit | 8 | 1.00 h | 3.9 GiB |  |
| L12 | oneshot | `solve_by_sat [myMulComm, myMulAssoc] (nodes := 10) (timeout := 10800)` | time limit | 10 | 3.00 h | 7.3 GiB |  |
| L13 | search | `solve_by_sat [myPowSucc, myMulSucc, my_pow_add] (maxNodes := 16) (timeout := 3600)` | time limit | 8 | 1.00 h | 3.7 GiB |  |
| L13 | oneshot | `solve_by_sat [myPowSucc, myMulSucc, my_pow_add] (nodes := 10) (timeout := 10800)` | proof | 10 | 21.5 min | 6.0 GiB | N = 10; exact term compiles |
| L14 | search | `solve_by_sat [myAddAssoc, myAddComm] (maxNodes := 16) (timeout := 3600)` | proof | 7 | 8.6 min | 3.0 GiB | N = 7, minimal; exact term compiles |
| C1 | search | `by solve_by_sat (maxNodes := 16) (timeout := 3600)` | proof | 4 | 3 s | 0.4 GiB | N = 4, minimal; exact term compiles |
| C2 | search | `solve_by_sat [my_mul_eq_zero] (maxNodes := 16) (timeout := 3600)` | proof | 7 | 32 s | 1.0 GiB | N = 7, minimal; exact term compiles |
| C3 | search | `by solve_by_sat (maxNodes := 16) (timeout := 3600)` | proof | 3 | 2 s | 0.3 GiB | N = 3, minimal; exact term compiles |
| C4 | search | `solve_by_sat [my_mul_eq_zero] (maxNodes := 16) (timeout := 3600)` | proof | 6 | 13 s | 0.9 GiB | N = 6, minimal; exact term compiles |
| C5 | search | `by solve_by_sat [myMulSucc] (maxNodes := 16) (timeout := 3600)` | proof | 7 | 1.8 min | 1.5 GiB | N = 7, minimal; exact term compiles |
| C6 | search | `solve_by_sat (maxNodes := 16) (timeout := 3600)` | proof | 3 | 2 s | 0.3 GiB | N = 3, minimal; exact term compiles |
| C7 | search | `solve_by_sat! [my_mul_eq_zero] (maxNodes := 16) (timeout := 7200)` | time limit | 9 | 4.00 h | 2.6 GiB |  |
| C8 | search | `solve_by_sat! [my_mul_eq_zero, myMulSucc] (maxNodes := 16) (timeout := 7200)` | time limit | 9 | 4.00 h | 5.2 GiB |  |
| C9 | search | `solve_by_sat! [my_mul_eq_zero, myMulSucc] (maxNodes := 16) (timeout := 7200)` | time limit | 9 | 4.00 h | 3.4 GiB |  |
| C10 | search | `solve_by_sat! [my_mul_eq_zero, myMulSucc] (maxNodes := 16) (timeout := 7200)` | time limit | 9 | 4.00 h | 3.5 GiB |  |
