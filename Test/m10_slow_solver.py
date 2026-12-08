#!/usr/bin/env python3
"""Milestone 10 (M10_PLAN 2.2, 2.4; testing only): a SAT solver for `SOLVE_BY_SAT_SOLVER` whose answer time does not
depend on the machine. It reads the DIMACS header of its last argument: a CNF with more than SOLVE_BY_SAT_SLOW_ABOVE
clauses (default 0) never gets an answer (the process sleeps for an hour, until the tactic's time limit or cancellation
kills it); a smaller one is solved by the toolchain's CaDiCaL (this process becomes CaDiCaL, so it keeps its pid).
Used by `Test/M10Timeout.lean` and `Test/M10Cancel.lean` (run by `run_all.sh` with the variables set)."""
import os, subprocess, sys, time
path = sys.argv[-1]
clauses = None
with open(path) as f:
    for line in f:
        if line.startswith("p cnf"):
            clauses = int(line.split()[3])
            break
if clauses is None or clauses > int(os.environ.get("SOLVE_BY_SAT_SLOW_ABOVE", "0")):
    time.sleep(3600)
    sys.exit(1)
cad = os.path.join(subprocess.check_output(["lean", "--print-prefix"], text=True).strip(), "bin", "cadical")
os.execv(cad, [cad] + sys.argv[1:])
