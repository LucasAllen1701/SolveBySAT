#!/usr/bin/env python3
"""10d-fix-4 step 7.1 (M10_PLAN 7.8.2): the goal files of the long runs, and their manifest.

usage: python3 eval/m10/long/make_goals.py            (from the repository's root)

Reads eval/m10/owner/Test2.lean (md5 7ecd968c…, checked) and, for group C, Q1's proof of my_mul_left_cancel
(eval/m10/fix4/Q1.lean, which compiles unchanged: eval/m10/fix4/checks.txt). Each goal file is every line of Test2.lean
before the goal's theorem as it is, then `set_option maxHeartbeats 0`, then the theorem as the owner wrote it (group C:
as Q1 has it) with the call in place of the tactics the table names, and nothing after the theorem. The call is written
with the search phase's options; `run.py` writes the one-shot phase's file from it. With `--sorry`, `sorry` replaces
the call (the check of 7.8.2, before any run): goals_sorry/.

Writes eval/m10/long/goals/{L1..L14,C1..C10}.lean, goals_sorry/ (the same with `sorry`) and manifest.jsonl (id,
theorem, the lines replaced, the call as the table gives it, the options of the search phase, the file).
"""
import hashlib, json, os, sys

SRC = "eval/m10/owner/Test2.lean"
MD5 = "7ecd968cbbfca02c0acaf8aa7038e76a"
Q1 = "eval/m10/fix4/Q1.lean"
OUT = "eval/m10/long"
SEARCH_L = "(maxNodes := 16) (timeout := 3600)"
SEARCH_C = SEARCH_L
SEARCH_CBANG = "(maxNodes := 16) (timeout := 7200)"

# group L: id, theorem, its lines in Test2.lean (first, last), the lines replaced (first, last), the call
L = [
    ("L1", "myAddAssoc", (52, 60), (56, 60), "solve_by_sat [myAddSucc]"),
    ("L2", "myMulSucc", (98, 117), (103, 117), "solve_by_sat [mySuccMul, myAddSucc, myAddAssoc, myAddComm]"),
    ("L3", "myDistrib", (126, 131), (130, 131), "solve_by_sat [myAddSucc, myMulSucc, myAddAssoc]"),
    ("L4", "myRightDistrib", (133, 135), (134, 135), "solve_by_sat [myMulComm, myDistrib]"),
    ("L5", "myMulAssoc", (137, 142), (141, 142), "solve_by_sat [myMulSucc, myDistrib]"),
    ("L6", "my_mul_right_eq_one", (226, 234), (231, 234), "solve_by_sat [mySuccAdd]"),
    ("L7", "my_pow_one", (274, 277), (275, 277), "solve_by_sat [mySuccMul, myZeroMul]"),
    ("L8", "my_one_pow", (279, 288), (284, 288), "solve_by_sat [mySuccMul, myZeroMul]"),
    ("L9", "my_pow_two", (290, 292), (291, 292), "solve_by_sat [mySuccMul, myZeroMul]"),
    ("L10", "my_pow_add", (294, 299), (298, 299), "solve_by_sat [myAddSucc, myPowSucc, myMulAssoc]"),
    ("L11", "my_mul_pow", (301, 307), (303, 304), "solve_by_sat [mySuccMul, myZeroMul]"),
    ("L12", "my_mul_pow", (301, 307), (306, 307), "solve_by_sat [myMulComm, myMulAssoc]"),
    ("L13", "my_pow_pow", (309, 314), (313, 314), "solve_by_sat [myPowSucc, myMulSucc, my_pow_add]"),
    ("L14", "my_add_sq", (316, 323), (322, 323), "solve_by_sat [myAddAssoc, myAddComm]"),
]
# the tables' descriptions of what each call replaces (for the manifest and the report)
L_WHAT = {
    "L1": "the succ case's tactics", "L2": "the succ case's tactics", "L3": "the succ case's tactics",
    "L4": "the theorem's tactics", "L5": "the succ case's tactics",
    "L6": "the tactics after `rcases s with ⟨d, hd⟩`", "L7": "the theorem's tactics",
    "L8": "the succ case's tactics", "L9": "the theorem's tactics", "L10": "the succ case's tactics",
    "L11": "the zero case's tactics", "L12": "the succ case's tactics after its `rw`",
    "L13": "the succ case's tactics", "L14": "the tactics after the four `rw` lines",
}

# group C: lines of Q1's theorem (1 = the theorem's line), the lines replaced, the call, how it replaces them
#   term: the term after `:=` on the first line, through the last line, is replaced by `by CALL`
#   tactic: the lines are replaced by CALL, at the indentation of the first line
C = [
    ("C1", (7, 7), "term", "by solve_by_sat", "`zero` case, `succ d`: the term of `have h'`"),
    ("C2", (8, 10), "tactic", "solve_by_sat [my_mul_eq_zero]", "`zero` case, `succ d`: the `cases …` block after `have h'`"),
    ("C3", (14, 14), "term", "by solve_by_sat", "`succ n` case, `zero`: the term of `have h'`"),
    ("C4", (15, 17), "tactic", "solve_by_sat [my_mul_eq_zero]", "`succ n` case, `zero`: the `cases …` block after `have h'`"),
    ("C5", (19, 21), "term", "by solve_by_sat [myMulSucc]", "`succ n` case, `succ d`: the term of `have h'`"),
    ("C6", (22, 22), "tactic", "solve_by_sat", "`succ n` case, `succ d`: the final `exact`"),
    ("C7", (4, 10), "tactic", "solve_by_sat! [my_mul_eq_zero]", "the `zero` case's tactics"),
    ("C8", (12, 22), "tactic", "solve_by_sat! [my_mul_eq_zero, myMulSucc]", "the `succ n ih` case's tactics"),
    ("C9", (2, 22), "tactic", "solve_by_sat! [my_mul_eq_zero, myMulSucc]", "the theorem's tactics"),
    ("C10", (2, 22), "tactic", "solve_by_sat! [my_mul_eq_zero, myMulSucc]",
     "the theorem's tactics, with the statement `(a : ℕ) (ha : a ≠ zero) : ∀ b c, myMul a b = myMul a c → b = c`"),
]
C10_STATEMENT = "theorem my_mul_left_cancel (a : ℕ) (ha : a ≠ zero) : ∀ b c, myMul a b = myMul a c → b = c := by"


def indent(s):
    return len(s) - len(s.lstrip(" "))


def is_comment(s):
    return s.strip().startswith("--")


def replace_tactics(th, first, last, call):
    """`th`: the theorem's lines (index 0 = the theorem's line); `first`, `last`: 1-based within it. The tactics of
    lines first..last are replaced by `call`. When the first line is a case arm (`| … => tactics`), the arm stays
    and the call follows `=> `; otherwise the call takes the indentation of the first line that is not a comment."""
    lines = th[first - 1:last]
    head = lines[0]
    if head.lstrip().startswith("|") and "=>" in head and head.split("=>", 1)[1].strip() and not is_comment(head.split("=>", 1)[1]):
        new = [head.split("=>", 1)[0] + "=> " + call]
    else:
        code = [l for l in lines if l.strip() and not is_comment(l)]
        new = [" " * indent(code[0]) + call]
    return th[:first - 1] + new + th[last:]


def replace_term(th, first, last, call):
    head = th[first - 1]
    assert ":=" in head, head
    new = [head.split(":=", 1)[0] + ":= " + call]
    return th[:first - 1] + new + th[last:]


def main():
    sorry = "--sorry" in sys.argv
    src = open(SRC, encoding="utf-8").read()
    if hashlib.md5(src.encode()).hexdigest() != MD5:
        sys.exit(f"{SRC}: md5 is not {MD5}")
    T = src.split("\n")
    # no live call before any goal: every `solve_by_sat` in Test2.lean is an attribute or in a comment
    for i, l in enumerate(T, 1):
        code = l.split("--", 1)[0]
        if "solve_by_sat" in code.replace("@[solve_by_sat]", ""):
            sys.exit(f"{SRC}:{i}: a call outside a comment: {l}")
    q1 = open(Q1, encoding="utf-8").read().split("\n")
    s = [i for i, l in enumerate(q1) if l.startswith("theorem my_mul_left_cancel")][0]
    e = [i for i, l in enumerate(q1) if l.startswith("theorem my_mul_right_eq_self")][0]
    proof = q1[s:e]
    while proof and not proof[-1].strip():
        proof.pop()
    assert len(proof) == 22, len(proof)
    assert q1[:s] == T[:s], "Q1.lean's lines before the theorem differ from Test2.lean's"
    gdir = os.path.join(OUT, "goals_sorry" if sorry else "goals")
    os.makedirs(gdir, exist_ok=True)
    manifest = []
    for gid, thm, (a, b), (f, l), call in L:
        assert T[a - 1].startswith(f"theorem {thm} "), (gid, T[a - 1])
        th = T[a - 1:b]
        full = "sorry" if sorry else f"{call} {SEARCH_L}"
        body = replace_tactics(th, f - a + 1, l - a + 1, full)
        text = "\n".join(T[:a - 1] + ["set_option maxHeartbeats 0", ""] + body) + "\n"
        path = os.path.join(gdir, f"{gid}.lean")
        open(path, "w", encoding="utf-8").write(text)
        manifest.append({"id": gid, "group": "L", "theorem": thm, "theorem_lines": [a, b], "replaced": [f, l],
                         "replaced_what": L_WHAT[gid], "call": call, "options": SEARCH_L, "file": f"{OUT}/goals/{gid}.lean"})
    for gid, (f, l), how, call, what in C:
        bang = call.startswith("solve_by_sat!")
        opts = SEARCH_CBANG if bang else SEARCH_C
        full = ("by sorry" if how == "term" else "sorry") if sorry else f"{call} {opts}"
        th = list(proof)
        if gid == "C10":
            th[0] = C10_STATEMENT
        body = replace_term(th, f, l, full) if how == "term" else replace_tactics(th, f, l, full)
        text = "\n".join(T[:s] + ["set_option maxHeartbeats 0", ""] + body) + "\n"
        path = os.path.join(gdir, f"{gid}.lean")
        open(path, "w", encoding="utf-8").write(text)
        manifest.append({"id": gid, "group": "C", "theorem": "my_mul_left_cancel", "theorem_lines": [s + 1, s + 22],
                         "replaced": [s + f, s + l], "replaced_what": what, "call": call, "options": opts,
                         "file": f"{OUT}/goals/{gid}.lean"})
    if not sorry:
        with open(os.path.join(OUT, "manifest.jsonl"), "w", encoding="utf-8") as h:
            for m in manifest:
                h.write(json.dumps(m, ensure_ascii=False) + "\n")
    print(f"{len(manifest)} goal files in {gdir}" + ("" if sorry else f"; {OUT}/manifest.jsonl"))


if __name__ == "__main__":
    main()
