# 9a-5 pilot: projection of the whole stage (M9_PLAN 6.7, step 4)

| part | pilot runs | mean s per run (a crash at its elapsed time, or 300 s) | runs in the part | projected h for the rest |
| --- | ---: | ---: | ---: | ---: |
| strict_B | 5 | 8.1 | 40 | 0.08 |
| strict_R | 5 | 25.0 | 400 | 2.74 |
| mid_B | 5 | 11.6 | 40 | 0.11 |
| mid_R | 5 | 39.8 | 400 | 4.37 |

- **Total: 7.3 h** for the runs left (the bound of 6.7 is 48 h). The sizes of step 3 are done.
- The driver adds a few seconds per shard (the import, about 10 s, per shard of 50).
