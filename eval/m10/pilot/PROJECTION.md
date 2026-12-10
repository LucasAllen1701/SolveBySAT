# 10c pilot: projection of the whole stage (M10_PLAN 4.3)

| part | pilot runs | mean s per run (a crash at its elapsed time, or the watchdog) | runs in the part | projected h for the rest |
| --- | ---: | ---: | ---: | ---: |
| off | 5 | 15.0 | 600 | 2.48 |
| defaults | 5 | 7.4 | 600 | 1.22 |
| bang | 3 | 35.4 | 360 | 3.51 |
| L1 | 5 | 102.1 | 15 | 0.28 |
| L2 | 5 | 609.9 | 50 | 7.62 |

- **Total: 15.1 h** for the runs left (the bound of 4.3 is 96 h).
- `bang`'s size is projected from the pilot's share of goals the defaults did not prove.
- The driver adds the import (about 10 s) per shard: 12 shards in each final part, one per run in L1 and L2 (about 11 min in all).
