#!/usr/bin/env bash
# 9a-4 (M9_PLAN 6.3): the rerun, detached: `setsid nohup Test/m9a4_full.sh > eval/m9a4/full_driver.log 2>&1 &`.
# 9a-3's 400 runs with rewriteTrim on (resuming past the pilot's). The 9a-4 stop rule (exit 11) or a decoder failure
# (exit 3) ends it. Resumable: run it again.
cd "$(dirname "$0")/.."
python3 Test/m9a4_run.py runs full || { echo "m9a4_full: STOP (runs exited $?)"; exit 1; }
echo "m9a4_full: done"
