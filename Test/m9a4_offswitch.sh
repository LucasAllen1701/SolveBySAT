#!/usr/bin/env bash
# 9a-4 (M9_PLAN 6.3): the off-switch with rewrite on. With iffEq and rewrite on, rewriteTrim off (9a-3's setting
# `rw`, R1 and R2 on), the DIMACS of the 20 specs of eval/m9a4/specs_offswitch.jsonl (the first 10 of group 1 and
# the first 10 of group 2 of eval/m9a3/specs.jsonl) at N = 3 must be byte-identical to 9a-3's code's
# (eval/m9a4/offswitch_md5.txt, recorded before any 9a-4 change). The 54 encodings with every milestone 9
# option off are Test/m8c1_offswitch.sh's. The files (about 0.4 GB) go to a scratch directory on disk.
set -uo pipefail
cd "$(dirname "$0")/.."
lake build eval_run >/dev/null || exit 1
dir=$(mktemp -d "$PWD/eval/.offswitch9a4.XXXXXX")
trap 'rm -rf "$dir"' EXIT
.lake/build/bin/eval_run dimacs9a eval/m9a4/specs_offswitch.jsonl "$dir" 3 rw || exit 1
want=$(grep -v '^#' eval/m9a4/offswitch_md5.txt)
got=$(cd "$dir" && ls | sort -n | xargs md5sum)
n=$(echo "$want" | wc -l)
if [ "$want" == "$got" ]; then
  echo "PASS off-switch (rewriteTrim off): $n of $n DIMACS files byte-identical to 9a-3's code"
else
  diff <(echo "$want") <(echo "$got") | head -20
  echo "FAIL off-switch (rewriteTrim off): DIMACS differs from eval/m9a4/offswitch_md5.txt"; exit 1
fi
