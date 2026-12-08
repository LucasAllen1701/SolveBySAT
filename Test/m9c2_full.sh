#!/usr/bin/env bash
# 9c-2 (M9_PLAN 6.10): the full runs of every part, then the sizes, detached:
#   setsid nohup Test/m9c2_full.sh > eval/m9c2/full_driver.log 2>&1 &
# Each step publishes eval/m9c2 (commit and push) as it goes; a stop ends the script with the step's exit code.
cd "$(dirname "$0")/.."
python3 Test/m9c2_run.py runs full --publish || exit $?
python3 Test/m9c2_run.py sizes --publish || exit $?
python3 Test/m9c2_run.py check
rc=$?
python3 Test/m9c2_run.py publish "eval/m9c2: full runs and sizes done (check exit $rc)"
exit $rc
