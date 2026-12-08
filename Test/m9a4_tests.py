#!/usr/bin/env python3
"""9a-4: eval/m9a4/tests/*.txt, the outputs of the 9a-4 tests, cut from a run_all.sh log (the end record).

  python3 Test/m9a4_tests.py eval/m9a4/run_all_end.log

Each file is one section of the log (from its "== name" line to the next), so the report reads the tests' own output.
"""
import os, sys

SECTIONS = {"off-switch (milestone 8 flags and milestone 9 options off)": "offswitch_54",
            "test_m9diff": "test_m9diff",
            "9a-4 off-switch (rewriteTrim off)": "offswitch_trim_off",
            "Lean suite, rewriteTrim off and on": "lean_trim",
            "9a-4 stop rule": "stopcheck"}


def main(log):
    out = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "eval", "m9a4", "tests")
    os.makedirs(out, exist_ok=True)
    cur, got = None, {}
    for l in open(log):
        if l.startswith("== "):
            cur = SECTIONS.get(l[3:].strip())
            if cur:
                got[cur] = []
            continue
        if l.startswith(("real\t", "user\t", "sys\t", "exit ")):
            cur = None
        if cur:
            got[cur].append(l)
    missing = [v for v in SECTIONS.values() if v not in got]
    if missing:
        print("missing sections: " + ", ".join(missing)); return 1
    for name, lines in got.items():
        open(os.path.join(out, name + ".txt"), "w").write("".join(lines))
    print(f"wrote {len(got)} files to eval/m9a4/tests/")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1]))
