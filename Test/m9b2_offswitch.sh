#!/usr/bin/env bash
# 9b-2 (M9_PLAN 6.12): the off-switch. With `byCases` and `byContra` off (the harness's default and the tactic's):
# - the 54 encodings with every milestone 9 option off (Test/m8c1_offswitch.sh, eval/m8b/dimacs_md5.txt);
# - with every earlier milestone 9 option on (iffEq, rewrite, rewriteTrim, cases, induction, inductionProofFields:
#   setting rwtrimcasesindpf), the DIMACS of the 20 fixed specs (eval/m9a4/specs_offswitch.jsonl) at N = 3 and N = 5,
#   against the code before 9b-2 (eval/m9b2/offswitch_md5.txt, written by eval_run at 949c5fb);
# each byte-identical. The files go to a scratch directory on disk.
set -uo pipefail
cd "$(dirname "$0")/.."
status=0
Test/m8c1_offswitch.sh | tail -1 || status=1
lake build eval_run >/dev/null || exit 1
dir=$(mktemp -d "$PWD/eval/.offswitch9b2.XXXXXX")
trap 'rm -rf "$dir"' EXIT
got=""
for N in 3 5; do
  SOLVE_BY_SAT_EVAL_FLAGS= .lake/build/bin/eval_run dimacs9a eval/m9a4/specs_offswitch.jsonl "$dir/$N" $N rwtrimcasesindpf >/dev/null || exit 1
  got+=$(cd "$dir/$N" && ls | sort -n | xargs md5sum | sed "s/^/$N /")$'\n'
done
want=$(grep -v '^#' eval/m9b2/offswitch_md5.txt)
got=$(printf '%s' "$got")
n=$(echo "$want" | wc -l)
if [ "$want" == "$got" ]; then
  echo "PASS off-switch (byCases, byContra off; every earlier milestone 9 option on): $n of $n DIMACS files byte-identical to the code before 9b-2"
else
  diff <(echo "$want") <(echo "$got") | head -20
  echo "FAIL off-switch (9b-2 options off): DIMACS differs from eval/m9b2/offswitch_md5.txt"; status=1
fi
exit $status
