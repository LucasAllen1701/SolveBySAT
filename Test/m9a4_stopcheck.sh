#!/usr/bin/env bash
# 9a-4 (M9_PLAN 6.3): the driver's 9a-4 stop rule, by hand-made cases and end to end.
#   1. `eval_driver.py m9a4-selftest`: each stop flags its hand-made case, and the agreements pass.
#   2. One real run (a control goal that 9a-3 proved at N = 2, with the 9a-4 settings): with its true expectation
#      the driver exits 0; with a hand-made expectation that says 9a-3 proved it at N = 1 it must stop with exit 11.
set -uo pipefail
cd "$(dirname "$0")/.."
status=0
python3 Test/eval_driver.py m9a4-selftest || status=1
lake build eval_run >/dev/null || exit 1
key="main:B/UInt16.toFin_ofNatTruncate_of_le/0"
tmp=$(mktemp -d "$PWD/eval/.m9a4stop.XXXXXX")
trap 'rm -rf "$tmp"' EXIT
grep -F "\"key\": \"$key\"" eval/m9a3/specs.jsonl > "$tmp/specs.jsonl"
grep -F "\"key\": \"$key\"" eval/m9a4/expect.jsonl > "$tmp/expect_true.jsonl"
sed 's/"a3_N": 2/"a3_N": 1/' "$tmp/expect_true.jsonl" > "$tmp/expect_wrong.jsonl"
if [ "$(wc -l < "$tmp/specs.jsonl")" != 1 ] || ! grep -q '"a3_N": 1' "$tmp/expect_wrong.jsonl"; then
  echo "FAIL 9a-4 stop check: $key not found as expected"; exit 1
fi
export SOLVE_BY_SAT_EVAL_FLAGS=nodeBounds,exclusivePairs,iffEq,rewrite,rewriteTrim
SOLVE_BY_SAT_EVAL_M9A4="$tmp/expect_true.jsonl" python3 Test/eval_driver.py run "$tmp/specs.jsonl" "$tmp/ok" > "$tmp/ok.log" 2>&1
rc=$?
out=$(python3 -c "import json,sys; r=json.loads(open(sys.argv[1]).readline()); print(r['outcome'], r.get('N'))" "$tmp/ok/results.jsonl" 2>/dev/null)
if [ $rc -eq 0 ] && [ "$out" = "proved 2" ]; then echo "PASS 9a-4 driver, true expectation: exit 0 ($out)"
else echo "FAIL 9a-4 driver, true expectation: exit $rc ($out)"; tail -5 "$tmp/ok.log"; status=1; fi
SOLVE_BY_SAT_EVAL_M9A4="$tmp/expect_wrong.jsonl" python3 Test/eval_driver.py run "$tmp/specs.jsonl" "$tmp/wrong" > "$tmp/wrong.log" 2>&1
rc=$?
if [ $rc -eq 11 ] && grep -q "9a-4 stop rule" "$tmp/wrong.log"; then echo "PASS 9a-4 driver, hand-made different N: exit 11: $(grep STOP "$tmp/wrong.log")"
else echo "FAIL 9a-4 driver, hand-made different N: exit $rc"; tail -5 "$tmp/wrong.log"; status=1; fi
[ $status -eq 0 ] && echo "PASS 9a-4 stop rule (M9_PLAN 6.3)" || echo "FAIL 9a-4 stop rule"
exit $status
