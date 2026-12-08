#!/usr/bin/env bash
# 9b (M9_PLAN 5.2): the off-switch with rewrite on. With cases off and 9a-4's run setting (iffEq, rewrite,
# rewriteTrim on, R1 and R2 on), the DIMACS of 9a-4's 20 off-switch specs (eval/m9a4/specs_offswitch.jsonl) at
# N = 3 must be byte-identical to 9a-4's code's (eval/m9b/offswitch_md5.txt, recorded at 006e8bc, before any
# 9b code). The 54 encodings with every milestone 9 option off are Test/m8c1_offswitch.sh's. The files go to a
# scratch directory on disk.
set -uo pipefail
cd "$(dirname "$0")/.."
lake build eval_run >/dev/null || exit 1
dir=$(mktemp -d "$PWD/eval/.offswitch9b.XXXXXX")
trap 'rm -rf "$dir"' EXIT
.lake/build/bin/eval_run dimacs9a eval/m9a4/specs_offswitch.jsonl "$dir" 3 rwtrim || exit 1
want=$(grep -v '^#' eval/m9b/offswitch_md5.txt)
got=$(cd "$dir" && ls | sort -n | xargs md5sum)
n=$(echo "$want" | wc -l)
if [ "$want" == "$got" ]; then
  echo "PASS off-switch (cases off, rewrite and rewriteTrim on): $n of $n DIMACS files byte-identical to 9a-4's code"
else
  diff <(echo "$want") <(echo "$got") | head -20
  echo "FAIL off-switch (cases off): DIMACS differs from eval/m9b/offswitch_md5.txt"; exit 1
fi
