# 9b pilot: projection of the full run (M9_PLAN 5.4)

| run | pilot runs | mean s per run (a crash counted as the 300 s watchdog) | runs in the full run | projected h |
| --- | --- | --- | --- | --- |
| B_off | 5 | 0.7 | 40 | 0.01 |
| B_cases | 5 | 0.5 | 40 | 0.01 |
| B_rw | 5 | 0.7 | 40 | 0.01 |
| B_all | 5 | 0.5 | 40 | 0.01 |
| F | 5 | 17.6 | 49 | 0.24 |
| R | 5 | 137.8 | 400 | 15.31 |

- Runs: 15.57 h projected (the driver adds a few seconds per shard).
- Sizes (N = 5, with and without cases): 31 s for the pilot's 10 specs, 3.1 s per spec, 449 specs: 0.39 h projected.
- **Total: 16.0 h** (the bound of 5.4 is about 24 h).
