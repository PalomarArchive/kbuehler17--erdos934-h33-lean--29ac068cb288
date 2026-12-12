#!/usr/bin/env bash
# Build the given leaf modules one after another, logging wall time per module.
# Usage: build_queue.sh LOG MOD1 MOD2 ...
# Needs `lake` on PATH (install via elan); falls back to the default elan location.
command -v lake >/dev/null 2>&1 || export PATH="$HOME/.elan/bin:$PATH"
cd "$(dirname "$0")/.."
log=$1; shift
for m in "$@"; do
  s=$(date +%s)
  if lake build "Upper.Leaves.$m" > "work/logs/build_$m.log" 2>&1; then st=ok; else st=FAIL; fi
  echo "$m $st $(( $(date +%s) - s ))s" >> "$log"
done
echo DONE >> "$log"
