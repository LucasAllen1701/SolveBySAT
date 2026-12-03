# 9c pilot: projection of the whole stage (M9_PLAN 6.8)

| part | pilot runs | mean s per run (a crash at its elapsed time, or 300 s) | runs in the part | projected h for the rest |
| --- | ---: | ---: | ---: | ---: |
| B2_off | 5 | 2.1 | 40 | 0.02 |
| B2_ind | 5 | 0.8 | 40 | 0.01 |
| B2_rwc | 5 | 3.0 | 40 | 0.03 |
| B2_rwci | 5 | 1.1 | 40 | 0.01 |
| B2_rwcim | 5 | 1.4 | 40 | 0.01 |
| F2 | 5 | 69.2 | 139 | 2.58 |
| B | 5 | 9.5 | 40 | 0.09 |
| R | 5 | 19.7 | 400 | 2.16 |

- **Total: 4.9 h** for the runs left (the bound of 6.8 is 48 h), plus the sizes (539 specs in 2 settings at N = 5).
- The driver adds a few seconds per shard (the import, about 10 s, per shard of 50).
