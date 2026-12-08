"""Milestone 10 (M10_PLAN 2.1, 2.9): compare two run_all logs once times and source positions are normalized, as the
defaults stage did (NOTES.md, "End of milestone 9: the defaults", step 2).

usage: python3 Test/m10_logcmp.py OLD.log NEW.log

Normalized: times (`[71 ms]`, `12 ms`, `3.4 s`, `(2.7s)`, `347s`), source positions (`File.lean:12:3` -> `File.lean:L:C`),
temporary paths (`/tmp/…`, `logs kept in …`), the build's job count and the final status line's dates. Prints the
differing lines (a unified diff) and a summary; exits 0 when the normalized logs are equal, 1 otherwise. The positions
that moved are listed per file with their shifts (min and max), so that a uniform shift (a pin block) can be seen."""
import difflib, re, sys
from collections import defaultdict

POS = re.compile(r"((?:Test|eval|SolveBySat)/[\w./-]+\.lean):(\d+):(\d+)")
TIME = [
    (re.compile(r"\[\d+(\.\d+)? ?ms\]"), "[T]"),
    (re.compile(r"\(\d+(\.\d+)?m?s\)"), "(T)"),
    (re.compile(r"\b\d+(\.\d+)? ?(ms|s|min)\b"), "T"),
]
TMP = [(re.compile(r"/tmp/[\w./-]+"), "/tmp/X"), (re.compile(r"logs kept in \S+"), "logs kept in X"),
       (re.compile(r"Build completed successfully \(\d+ jobs\)\."), "Build completed successfully (J jobs).")]


def norm(line):
    line = POS.sub(lambda m: f"{m.group(1)}:L:C", line)
    for r, s in TMP + TIME:
        line = r.sub(s, line)
    if line.startswith("run_all: exit status"):
        line = line.split(";")[0]
    return line


def positions(lines):
    out = defaultdict(list)
    for l in lines:
        for m in POS.finditer(l):
            out[m.group(1)].append(int(m.group(2)))
    return out


def main(a, b):
    A = open(a).read().splitlines()
    B = open(b).read().splitlines()
    nA, nB = [norm(l) for l in A], [norm(l) for l in B]
    diff = list(difflib.unified_diff(nA, nB, a, b, lineterm="", n=0))
    for l in diff:
        print(l)
    pa, pb = positions(A), positions(B)
    print(f"lines: {len(A)} and {len(B)}; normalized differences: "
          f"{sum(1 for l in diff if l[:1] in '+-' and not l.startswith(('+++', '---')))}")
    for f in sorted(set(pa) | set(pb)):
        xs, ys = pa.get(f, []), pb.get(f, [])
        if len(xs) == len(ys):
            d = sorted({y - x for x, y in zip(xs, ys)})
            if d != [0]:
                print(f"  {f}: {len(xs)} positions, line shift {d[0]}..{d[-1]}")
        else:
            print(f"  {f}: {len(xs)} positions against {len(ys)}")
    return 0 if not diff else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1], sys.argv[2]))
