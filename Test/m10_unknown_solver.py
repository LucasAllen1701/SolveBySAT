#!/usr/bin/env python3
"""10d-fix (M10_PLAN 7.5, decision 3.4; testing only): a SAT solver for `SOLVE_BY_SAT_SOLVER` that answers as CaDiCaL
2.1.2 does at its own `-t` limit: it prints `c UNKNOWN` and exits with status 0, at once. Used by
`Test/M10Unknown.lean` (run by `run_all.sh` with the variable set)."""
print("c UNKNOWN")
