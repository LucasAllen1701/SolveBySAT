#!/usr/bin/env bash
# 9b-m: wait for the start script (PID $1) to end, then run the full run if it finished (owner, 30 November 2026:
# go on to the full run whatever the projection). Detached: `setsid nohup Test/m9bm_chain.sh PID > /dev/null 2>&1 &`
cd "$(dirname "$0")/.."
while kill -0 "$1" 2>/dev/null; do sleep 60; done
if grep -q "^m9bm_start: done" eval/m9bm/start_driver.log; then
  exec Test/m9bm_full.sh > eval/m9bm/full_driver.log 2>&1
else
  echo "m9bm_chain: the start script did not finish; the full run was not launched" > eval/m9bm/full_driver.log
fi
