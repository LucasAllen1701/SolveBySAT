#!/usr/bin/env bash
# 9c (M9_PLAN 6.8): the off-switch. With `induction` off (the harness's default and the tactic's):
# - the 54 encodings with every milestone 9 option off (Test/m8c1_offswitch.sh, eval/m8b/dimacs_md5.txt);
# - with iffEq, rewrite (rewriteTrim) and cases on (setting rwtrimcases), the DIMACS of the 20 fixed specs
#   (eval/m9a4/specs_offswitch.jsonl) at N = 3, against 9b's code (eval/m9a5/offswitch_md5.txt, recorded before
#   9a-5 and unchanged by it, so before any 9c code);
# each byte-identical. The files go to a scratch directory on disk.
set -uo pipefail
cd "$(dirname "$0")/.."
status=0
Test/m8c1_offswitch.sh | tail -1 || status=1
lake build eval_run >/dev/null || exit 1
dir=$(mktemp -d "$PWD/eval/.offswitch9c.XXXXXX")
trap 'rm -rf "$dir"' EXIT
SOLVE_BY_SAT_EVAL_FLAGS= .lake/build/bin/eval_run dimacs9a eval/m9a4/specs_offswitch.jsonl "$dir" 3 rwtrimcases || exit 1
want=$(grep -v '^#' eval/m9a5/offswitch_md5.txt)
got=$(cd "$dir" && ls | sort -n | xargs md5sum)
n=$(echo "$want" | wc -l)
if [ "$want" == "$got" ]; then
  echo "PASS off-switch (induction off; iffEq, rewrite, rewriteTrim and cases on): $n of $n DIMACS files byte-identical to 9b's code"
else
  diff <(echo "$want") <(echo "$got") | head -20
  echo "FAIL off-switch (induction off): DIMACS differs from eval/m9a5/offswitch_md5.txt"; status=1
fi
exit $status
