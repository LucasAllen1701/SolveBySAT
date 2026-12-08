#!/usr/bin/env bash
# 9b (M9_PLAN 5.4): the full evaluation, detached: `setsid nohup Test/m9b_full.sh > eval/m9b/full_driver.log 2>&1 &`.
# The runs of every group and setting (resuming past the pilot's), then the countOnly sizes at N = 5 of groups R and F
# with and without cases. A 9b stop rule (exit 12) or a decoder failure (exit 3) ends it. Publishes eval/m9b (with
# STATUS.md) after each shard. Resumable: run it again.
cd "$(dirname "$0")/.."
python3 Test/m9b_run.py runs full --publish || { echo "m9b_full: STOP (runs exited $?)"; exit 1; }
python3 Test/m9b_run.py sizes full --publish || { echo "m9b_full: STOP (sizes exited $?)"; exit 1; }
python3 Test/m9b_run.py publish "eval/m9b: the runs and sizes are complete"
echo "m9b_full: done"
