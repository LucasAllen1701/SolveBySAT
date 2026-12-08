#!/usr/bin/env python3
"""10a step 4 (evidence only): a solver that waits 30 s, then runs the toolchain's CaDiCaL on its arguments, so that a
solve outlasts an edit. Its process is the one the tactic kills (no child before the exec)."""
import os, sys, time, glob
time.sleep(30)
cad = sorted(glob.glob(os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/cadical")))[0]
os.execv(cad, [cad] + sys.argv[1:])
