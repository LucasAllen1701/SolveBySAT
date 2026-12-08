#!/usr/bin/env bash
# 9a-5 (M9_PLAN 6.7, step 2): the off-switch. With rewriteMiddle off (and rewriteLiberal off), the DIMACS of 9a-4's 20
# off-switch specs (eval/m9a4/specs_offswitch.jsonl) at N = 3 in setting rwtrimcases (iffEq, rewrite, rewriteTrim,
# cases; R1 and R2 on) must be byte-identical to the code's before 9a-5 (eval/m9a5/offswitch_md5.txt). The same 20 in
# setting rwtrim are Test/m9b_offswitch.sh's, and the 54 encodings with every milestone 9 option off are
# Test/m8c1_offswitch.sh's; both are in run_all.sh. The files go to a scratch directory on disk.
set -uo pipefail
cd "$(dirname "$0")/.."
lake build eval_run >/dev/null || exit 1
dir=$(mktemp -d "$PWD/eval/.offswitch9a5.XXXXXX")
trap 'rm -rf "$dir"' EXIT
.lake/build/bin/eval_run dimacs9a eval/m9a4/specs_offswitch.jsonl "$dir" 3 rwtrimcases || exit 1
want=$(grep -v '^#' eval/m9a5/offswitch_md5.txt)
got=$(cd "$dir" && ls | sort -n | xargs md5sum)
n=$(echo "$want" | wc -l)
if [ "$want" == "$got" ]; then
  echo "PASS off-switch (rewriteMiddle off, cases, rewrite and rewriteTrim on): $n of $n DIMACS files byte-identical to the code before 9a-5"
else
  diff <(echo "$want") <(echo "$got") | head -20
  echo "FAIL off-switch (rewriteMiddle off): DIMACS differs from eval/m9a5/offswitch_md5.txt"; exit 1
fi
