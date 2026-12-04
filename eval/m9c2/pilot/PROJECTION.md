# 9c-2 pilot: projection of the whole stage (M9_PLAN 6.10)

| part | pilot runs | mean s per run (a crash at its elapsed time, or 300 s) | runs in the part | projected h for the rest |
| --- | ---: | ---: | ---: | ---: |
| B3_off | 5 | 0.6 | 24 | 0.00 |
| B3_ind | 5 | 1.0 | 24 | 0.01 |
| B3_rwci | 5 | 1.0 | 24 | 0.01 |
| F2 | 5 | 70.2 | 139 | 2.61 |
| B2 | 5 | 1.2 | 40 | 0.01 |
| R | 5 | 20.9 | 400 | 2.29 |

- **Total: 4.9 h** for the runs left (the bound of 6.10 is 48 h), plus the sizes (539 specs in 2 settings at N = 5).
- The driver adds a few seconds per shard (the import, about 10 s, per shard of 50).
