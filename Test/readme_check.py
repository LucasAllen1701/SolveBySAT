"""10b (M10_PLAN 3): the user guide cannot drift from the code.

usage: python3 Test/readme_check.py [README.md [Test/Readme.lean]]

Checks that every ```lean block of README.md appears in Test/Readme.lean, verbatim (a block indented in the README,
inside a list item, is compared with that indentation removed, as Markdown reads it) and in order, each starting at the
beginning of a line. `run_all.sh` then compiles Test/Readme.lean, so every block elaborates.

A block that the README shows with its messages is marked by the line `<!-- readme: output -->` (its messages are
information) or `<!-- readme: fails -->` (its message is an error) right before its fence; the next fenced block after
it (```text) is the message. In Test/Readme.lean such a block must follow

    /-- info: <the message> -/      (or error:)
    #guard_msgs in
    #norm_msgs in

with the README's message, its times (`0.12 s`) replaced by `_ s` as `#norm_msgs` does, as the docstring's text: so
Lean checks that the block gives exactly the message the README shows (and, for `fails`, that it fails). Exit 0 when
every check passes, 1 otherwise; each failure is printed.
"""
import re
import sys

FENCE = re.compile(r"^( *)```(\w*)\s*$")
MARK = re.compile(r"^<!-- readme: (output|fails) -->\s*$")
TIME = re.compile(r"(?<!\d)\d+\.\d\d s(?![A-Za-z])")
GUARD_TAIL = "#guard_msgs in\n#norm_msgs in\n"


def blocks(text):
    """The fenced blocks: (language, content, mark or None, line number of the fence)."""
    lines = text.split("\n")
    out = []
    i = 0
    while i < len(lines):
        m = FENCE.match(lines[i])
        if not m:
            i += 1
            continue
        indent, lang = len(m.group(1)), m.group(2)
        j = i + 1
        body = []
        while j < len(lines) and not (FENCE.match(lines[j]) and FENCE.match(lines[j]).group(2) == ""
                                      and len(FENCE.match(lines[j]).group(1)) == indent):
            body.append(lines[j][indent:] if lines[j][:indent].strip() == "" else lines[j])
            j += 1
        # the mark: the nearest non-blank line before the fence
        k = i - 1
        while k >= 0 and lines[k].strip() == "":
            k -= 1
        mk = MARK.match(lines[k].strip()) if k >= 0 else None
        out.append((lang, "\n".join(body) + "\n", mk.group(1) if mk else None, i + 1))
        i = j + 1
    return out


def main():
    readme = sys.argv[1] if len(sys.argv) > 1 else "README.md"
    lean = sys.argv[2] if len(sys.argv) > 2 else "Test/Readme.lean"
    src = open(readme, encoding="utf-8").read()
    test = open(lean, encoding="utf-8").read()
    bs = blocks(src)
    fails = []
    pos = 0
    n_lean = n_checked = 0
    for idx, (lang, body, mark, line) in enumerate(bs):
        if lang != "lean":
            if mark:
                fails.append(f"README.md:{line}: a `readme: {mark}` mark before a block that is not ```lean")
            continue
        n_lean += 1
        # verbatim, in order, at the start of a line
        at = pos
        while True:
            at = test.find(body, at)
            if at < 0 or at == 0 or test[at - 1] == "\n":
                break
            at += 1
        if at < 0:
            where = "anywhere" if test.find(body) < 0 else "after the previous block"
            fails.append(f"README.md:{line}: this ```lean block is not in {lean} {where}:\n{body}")
            continue
        pos = at + len(body)
        if not mark:
            if test[:at].endswith(GUARD_TAIL):
                fails.append(f"README.md:{line}: the block is guarded in {lean} but not marked in the README")
            continue
        n_checked += 1
        # the message shown: the next fenced block, ```text
        nxt = bs[idx + 1] if idx + 1 < len(bs) else None
        if not nxt or nxt[0] != "text":
            fails.append(f"README.md:{line}: a `readme: {mark}` block must be followed by a ```text block (its message)")
            continue
        shown = TIME.sub("_ s", nxt[1]).rstrip("\n")
        before = test[:at]
        if not before.endswith(GUARD_TAIL):
            fails.append(f"README.md:{line}: in {lean} the block must follow `#guard_msgs in` and `#norm_msgs in`")
            continue
        head = before[: -len(GUARD_TAIL)].rstrip("\n")
        if not head.endswith("-/") or head.rfind("/--") < 0:
            fails.append(f"README.md:{line}: in {lean} the guard has no docstring")
            continue
        doc = head[head.rfind("/--") + 3: -2].strip("\n ")
        sev = "error: " if mark == "fails" else "info: "
        if "\n---\n" in doc or not doc.startswith(sev):
            fails.append(f"README.md:{line}: in {lean} the guard must hold one message, starting `{sev.strip()}`")
            continue
        if doc[len(sev):] != shown:
            fails.append(f"README.md:{line}: the message shown differs from {lean}'s guard:\n--- README (times as _ s)\n"
                         f"{shown}\n--- {lean}\n{doc[len(sev):]}")
    for f in fails:
        print("FAIL", f)
    print(f"readme check: {n_lean} Lean blocks, {n_checked} with their messages, {len(fails)} failures")
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
