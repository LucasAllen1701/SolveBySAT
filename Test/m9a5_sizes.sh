#!/usr/bin/env bash
# 9a-5 (M9_PLAN 6.7, step 3), detached: `setsid nohup Test/m9a5_sizes.sh > eval/m9a5/sizes_driver.log 2>&1 &`
# The countOnly sizes at N = 5 of groups F and R with each version of the middle variant, 10 GB. Resumable.
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
python3 Test/m9a5_run.py sizes || { echo "m9a5_sizes: STOP (sizes exited $?)"; exit 1; }
echo "m9a5_sizes: done"
