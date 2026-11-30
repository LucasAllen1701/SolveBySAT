#!/usr/bin/env bash
# 9b-m (M9_PLAN 6.6), step 6, detached: `setsid nohup Test/m9bm_full.sh > eval/m9bm/full_driver.log 2>&1 &`
# The rest of the memory reruns (first, since they are the liberal runs' references where 9b crashed), the liberal
# variant, its sizes, and every stop rule again against the final references. A stop (exit 12 or 13) or a decoder
# failure (exit 3) ends it. Publishes eval/m9bm (with STATUS.md) after each shard. Resumable: run it again.
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
python3 Test/m9bm_run.py runs full --publish || { echo "m9bm_full: STOP (runs exited $?)"; exit 1; }
python3 Test/m9bm_run.py sizes full --publish || { echo "m9bm_full: STOP (sizes exited $?)"; exit 1; }
python3 Test/m9bm_run.py check || { echo "m9bm_full: STOP (check exited $?)"; exit 1; }
python3 Test/m9bm_run.py publish "eval/m9bm: the runs and sizes are complete"
echo "m9bm_full: done"
