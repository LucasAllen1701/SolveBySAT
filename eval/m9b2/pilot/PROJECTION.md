# 9b-2 pilot: projection of the whole stage (M9_PLAN 6.12)

| part | pilot runs | mean s per run (a crash at its elapsed time, or 300 s) | runs in the part | projected h for the rest |
| --- | ---: | ---: | ---: | ---: |
| B4_off | 5 | 1.4 | 24 | 0.01 |
| B4_bcc | 5 | 3.2 | 24 | 0.02 |
| B4_rwcbcc | 5 | 2.8 | 24 | 0.01 |
| B4_rwcbcci | 5 | 7.2 | 24 | 0.04 |
| B | 5 | 12.0 | 40 | 0.12 |
| R | 5 | 28.8 | 400 | 3.16 |

- **Total: 3.3 h** for the runs left (the bound of 6.12 is 48 h), plus the sizes (400 specs in 2 settings at N = 5).
- The driver adds a few seconds per shard (the import, about 10 s, per shard of 50).
