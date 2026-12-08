#!/usr/bin/env bash
# 9c-2 (M9_PLAN 6.10), step 9: the end record, detached: `setsid nohup Test/m9c2_end.sh > /dev/null 2>&1 &`
# eval/m9c2/run_all_end.log ends with run_all's exit status and duration.
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
log=eval/m9c2/run_all_end.log
t0=$(date +%s); d0=$(date '+%Y-%m-%d %H:%M:%S')
Test/run_all.sh > "$log" 2>&1; rc=$?
t1=$(date +%s)
echo "run_all: exit status $rc; started $d0, ended $(date '+%Y-%m-%d %H:%M:%S'), $(( (t1 - t0) / 60 )) min ($(( t1 - t0 )) s); tree $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- . ':!eval/m9c2/run_all_end.log' || echo ' (dirty)')" >> "$log"
