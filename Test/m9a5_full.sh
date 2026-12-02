#!/usr/bin/env bash
# 9a-5 (M9_PLAN 6.7), step 4, detached: `setsid nohup Test/m9a5_full.sh > eval/m9a5/full_driver.log 2>&1 &`
# strict_B and strict_R (the same-machine baseline), then mid_B and mid_R (rewriteMiddle, the chosen version), at
# 10 GB; then every stop rule again against the final strict results. A stop (exit 14) or a decoder failure (exit 3)
# ends it. Publishes eval/m9a5 (with STATUS.md) after each shard. Resumable: run it again.
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
python3 Test/m9a5_run.py runs full --publish || { echo "m9a5_full: STOP (runs exited $?)"; exit 1; }
python3 Test/m9a5_run.py check || { echo "m9a5_full: STOP (check exited $?)"; exit 1; }
python3 Test/m9a5_run.py publish "eval/m9a5: the runs are complete"
echo "m9a5_full: done"
