# Long runs (10d-fix-4, M10_PLAN 7.8.2): status

Updated 2026-12-22 13:49:06. Goals done: 2 of 24. Time so far: 4.15 h (the runs and the checks of the `exact` terms). Disk free: 40 GB.

| goal | phase | call | end | N | time | peak memory | proof |
| --- | --- | --- | --- | --- | --- | --- | --- |
| L1 | search | `solve_by_sat [myAddSucc] (maxNodes := 16) (timeout := 3600)` | proof | 9 | 9.1 min | 1.6 GiB | N = 9, minimal; exact term compiles |
| L2 | search | `solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm] (maxNodes := 16) (timeout := 3600)` | time limit | 9 | 1.00 h | 3.5 GiB |  |
| L2 | oneshot | `solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm] (nodes := 11) (timeout := 10800)` | time limit | 11 | 3.00 h | 5.4 GiB |  |
