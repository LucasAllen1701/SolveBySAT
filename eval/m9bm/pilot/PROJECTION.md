# 9b-m pilot: projection of the full run (M9_PLAN 6.6)

| part | pilot runs | mean s per run (a crash counted at its elapsed time, or 300 s) | runs in the full part | projected h |
| --- | --- | --- | --- | --- |
| mem (the 6 mem_ directories) | 5 | 108.4 | 117 | 3.37 (the 112 left) |
| lib_B | 5 | 13.0 | 40 | 0.13 (the 35 left) |
| lib_R | 5 | 54.2 | 400 | 5.95 (the 395 left) |
| lib_named | 2 | 7.3 | 2 | 0.00 (the 0 left) |

- Runs: 9.45 h projected (the driver adds a few seconds per shard; the memory reruns run one per shard, so each also pays the import, about 10 s).
- Sizes (N = 5, rwtrimcaseslib): 279 s for the pilot's 10 specs, 27.9 s per spec, 439 specs left: 3.40 h projected.
- **Total: 12.9 h** (the bound of 6.6 is about 24 h).
