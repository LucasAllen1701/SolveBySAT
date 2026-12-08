#!/usr/bin/env bash
# 9b-m (M9_PLAN 6.6), steps 3 and 6 of the stage, detached:
#   `setsid nohup Test/m9bm_start.sh > eval/m9bm/start_driver.log 2>&1 &`
# The full suite (eval/m9bm/run_all_start.log, ending with its exit status and duration), then the calibration runs
# (2.5 GB), the sizes consistency check, the pilot of the memory reruns and the liberal variant (10 GB), its sizes,
# and the projection. Any failure or stop ends it. Publishes eval/m9bm as it goes. Resumable, except the suite,
# which reruns: pass --skip-suite to start after it.
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
if [ "${1:-}" != "--skip-suite" ]; then
  log=eval/m9bm/run_all_start.log
  t0=$(date +%s); d0=$(date '+%Y-%m-%d %H:%M:%S')
  Test/run_all.sh > "$log" 2>&1; rc=$?
  t1=$(date +%s)
  echo "run_all: exit status $rc; started $d0, ended $(date '+%Y-%m-%d %H:%M:%S'), $(( (t1 - t0) / 60 )) min ($(( t1 - t0 )) s)" >> "$log"
  tail -1 "$log"
  python3 Test/m9bm_run.py publish "eval/m9bm: run_all at the start, exit status $rc"
  [ $rc -eq 0 ] || { echo "m9bm_start: STOP (run_all exited $rc)"; exit 1; }
fi
python3 Test/m9bm_run.py runs calib --publish || { echo "m9bm_start: STOP (calibration exited $?)"; exit 1; }
python3 Test/m9bm_run.py sizes check --publish || { echo "m9bm_start: STOP (sizes check exited $?)"; exit 1; }
python3 Test/m9bm_run.py runs pilot --publish || { echo "m9bm_start: STOP (pilot runs exited $?)"; exit 1; }
python3 Test/m9bm_run.py sizes pilot --publish || { echo "m9bm_start: STOP (pilot sizes exited $?)"; exit 1; }
python3 Test/m9bm_run.py project
python3 Test/m9bm_run.py publish "eval/m9bm: calibration and pilot complete, with the projection"
echo "m9bm_start: done"
