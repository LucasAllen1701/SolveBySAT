#!/usr/bin/env bash
# Milestone 10: a run_all record, detached: `setsid nohup Test/m10_runall.sh LOG > /dev/null 2>&1 &`
# LOG (e.g. eval/m10/run_all_pinned.log) ends with run_all's exit status, its duration and the tree.
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
log=${1:?usage: Test/m10_runall.sh LOG}
t0=$(date +%s); d0=$(date '+%Y-%m-%d %H:%M:%S')
Test/run_all.sh > "$log" 2>&1; rc=$?
t1=$(date +%s)
echo "run_all: exit status $rc; started $d0, ended $(date '+%Y-%m-%d %H:%M:%S'), $(( (t1 - t0) / 60 )) min ($(( t1 - t0 )) s); tree $(git rev-parse --short HEAD)$(git diff --quiet HEAD -- . ":!$log" || echo ' (dirty)')" >> "$log"
