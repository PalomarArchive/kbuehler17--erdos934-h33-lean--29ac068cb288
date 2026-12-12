#!/usr/bin/env bash
# Build the given leaf modules one after another, logging wall time per module.
# Usage: build_queue.sh LOG MOD1 MOD2 ...
export PATH=/opt/math/elan/bin:$PATH
cd "$(dirname "$0")/.."
log=$1; shift
for m in "$@"; do
  s=$(date +%s)
  if lake build "Upper.Leaves.$m" > "work/logs/build_$m.log" 2>&1; then st=ok; else st=FAIL; fi
  echo "$m $st $(( $(date +%s) - s ))s" >> "$log"
done
echo DONE >> "$log"
