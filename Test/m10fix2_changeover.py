#!/usr/bin/env python3
"""10d-fix-2, step 2 (M10_PLAN 7.6.2, the changeover's first step): rewrite every call option of the old form
`(X := v)` in the tests into `set_option solve_by_sat.X v in` before the tactic.

- Only real calls are rewritten: in Lean code and in Lean string literals (the `#reelab` calls, `elabText` texts), never in
  comments or docstrings (the expected messages of `#guard_msgs` are the tactic's output, not calls).
- Kept in the call: `(nodes := N)`, `(maxNodes := k)`, `(timeout := s)` (the prompt) and `(classical := b)` (7.6.2:
  "`classical` keeps its rule": it stays a call option, and its rule, the call's own `byCases`/`byContra` win, stays).
- A list of names becomes the setting's string of full names (`NAMES` below: each short name as the file resolves it).
- Left as they are, and listed: the calls whose meaning `set_option` would change, because a rule of the call reads the
  call's own options: `classical` with `byCases` or `byContra` in the same call (M10_PLAN 2.7: "unless the call sets
  them"), and `solve_by_sat!` with `rewriteMiddle`, `induction` or `inductionProofFields` (2.6: phase 2 turns them on
  "unless the call sets them"). Under the new syntax (6.1) they are written with the groups.
- `README.md` and `Test/Readme.lean` are not touched: `Test/readme_check.py` requires the README's blocks verbatim in
  `Test/Readme.lean`, and the README is the user's guide, which changes with the syntax (step 7).

Usage: python3 Test/m10fix2_changeover.py [--check] FILE...   (--check: report, write nothing)
"""
import re
import sys

KEEP = {"nodes", "maxNodes", "timeout", "classical"}
BOOLS = {"iffEq", "rewrite", "eqTrans", "rewriteLiberal", "rewriteMiddle", "cases", "induction",
         "inductionProofFields", "byCases", "byContra"}
LISTS = {"inductionUsing", "rewriteSymbols"}
# the full name of each listed name, as the file that lists it resolves it (checked: the tactic resolves the call's list
# with `realizeGlobalConstNoOverloadWithInfo`; the setting takes full names; the compiler rejects an unknown one)
NAMES = {
    ("M9c2Fix.lean", "recip_ind"): "M9c2Fix.recip_ind",
    ("M9c2Lean.lean", "Box.inductionOn"): "M9c2Lean.Box.inductionOn",
    ("M9c2Lean.lean", "le_ind"): "M9c2Lean.le_ind",
    (None, "Nat.strongRecOn"): "Nat.strongRecOn",
    (None, "Fin.induction"): "Fin.induction",
    (None, "Nat.mod.inductionOn"): "Nat.mod.inductionOn",
    (None, "MathBench3.Bag.inductionOn"): "MathBench3.Bag.inductionOn",
    (None, "Nat"): "Nat",
}

TOKEN = re.compile(r"solve_by_sat!?(?![\w.!?'])")
OPT = re.compile(r"\((\w+) := (true|false|\d+|\[[^\]]*\])\)")


def full_name(fname, n):
    base = fname.rsplit("/", 1)[-1]
    for key in ((base, n), (None, n)):
        if key in NAMES:
            return NAMES[key]
    raise SystemExit(f"{fname}: no full name for {n!r}: add it to NAMES")


def convert_text(text, fname, in_string, report):
    """Rewrite the calls in a stretch of code (or of a string literal's contents)."""
    out = []
    i = 0
    while True:
        m = TOKEN.search(text, i)
        if not m:
            out.append(text[i:])
            break
        start, j = m.start(), m.end()
        # the list, optional
        k = j
        lst = None
        mm = re.match(r"[ \t]*\[[^\]\n]*\]", text[k:])
        if mm:
            lst = mm.group(0).strip()
            k += mm.end()
        opts = []
        end = k
        while True:
            mo = re.match(r"\s*", text[end:])
            p = end + mo.end()
            mo2 = OPT.match(text, p)
            if not mo2:
                break
            opts.append((mo2.group(1), mo2.group(2)))
            end = mo2.end()
        moved = [(n, v) for n, v in opts if n not in KEEP]
        if not moved:
            out.append(text[i:j])
            i = j
            continue
        names = [n for n, _ in opts]
        bang = m.group(0).endswith("!")
        line = text.count("\n", 0, start)
        if ("classical" in names and ({"byCases", "byContra"} & set(names))) or \
                (bang and ({"rewriteMiddle", "induction", "inductionProofFields"} & set(names))):
            report.append(f"{fname}: KEPT (a rule reads the call's own options): {text[start:end]!r}")
            out.append(text[i:end])
            i = end
            continue
        pre = ""
        for n, v in moved:
            if n in BOOLS:
                pre += f"set_option solve_by_sat.{n} {v} in "
            elif n in LISTS:
                items = [s.strip() for s in v[1:-1].split(",") if s.strip()]
                s = ",".join(full_name(fname, x) for x in items)
                q = '\\"' if in_string else '"'
                pre += f"set_option solve_by_sat.{n} {q}{s}{q} in "
            else:
                raise SystemExit(f"{fname}: unknown call option {n!r} in {text[start:end]!r}")
        kept = [f"({n} := {v})" for n, v in opts if n in KEEP]
        call = " ".join([m.group(0)] + ([lst] if lst is not None else []) + kept)
        out.append(text[i:start])
        out.append(pre + call)
        report.append(f"{fname}: {' '.join(text[start:end].split())!r} -> {pre + call!r}")
        i = end
    return "".join(out)


def split_lean(src):
    """Segments (kind, text) of a Lean file: 'code', 'comment' (line, block, doc; nested), 'string' (the contents of a
    string literal, without its quotes; interpolated strings `s!"…"` included), 'char'."""
    segs = []
    i, n = 0, len(src)
    buf = []

    def flush():
        if buf:
            segs.append(("code", "".join(buf)))
            buf.clear()
    while i < n:
        c = src[i]
        if src.startswith("--", i):
            flush()
            j = src.find("\n", i)
            j = n if j < 0 else j
            segs.append(("comment", src[i:j]))
            i = j
        elif src.startswith("/-", i):
            flush()
            depth, j = 0, i
            while j < n:
                if src.startswith("/-", j):
                    depth += 1
                    j += 2
                elif src.startswith("-/", j):
                    depth -= 1
                    j += 2
                    if depth == 0:
                        break
                else:
                    j += 1
            segs.append(("comment", src[i:j]))
            i = j
        elif c == '"':
            flush()
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            segs.append(("quote", '"'))
            segs.append(("string", src[i + 1:j]))
            segs.append(("quote", '"'))
            i = j + 1
        elif c == "'" and i + 2 < n and (src[i + 2] == "'" or (src[i + 1] == "\\" and src[i + 3] == "'")):
            # a character literal ('"' among them); a prime in a name is never followed by a char and a quote here
            flush()
            j = src.index("'", i + 1 + (2 if src[i + 1] == "\\" else 1))
            segs.append(("char", src[i:j + 1]))
            i = j + 1
        else:
            buf.append(c)
            i += 1
    flush()
    return segs


def convert_file(path, report):
    src = open(path, encoding="utf-8").read()
    out = []
    for kind, text in split_lean(src):
        if kind == "code":
            out.append(convert_text(text, path, False, report))
        elif kind == "string":
            out.append(convert_text(text, path, True, report))
        else:
            out.append(text)
    new = "".join(out)
    # the comments (docstrings and expected messages among them) are untouched
    comments = lambda t: [x for k, x in split_lean(t) if k in ("comment", "char")]
    assert comments(new) == comments(src), path
    return src, new


def main():
    args = sys.argv[1:]
    check = "--check" in args
    files = [a for a in args if a != "--check"]
    changed = 0
    for f in files:
        report = []
        src, new = convert_file(f, report)
        for r in report:
            print(r)
        if new != src:
            changed += 1
            if not check:
                open(f, "w", encoding="utf-8").write(new)
    print(f"m10fix2_changeover: {changed} of {len(files)} files {'would change' if check else 'changed'}")


if __name__ == "__main__":
    main()
