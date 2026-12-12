#!/usr/bin/env bash
# Every 2 s: record the largest single-process RSS and the largest total RSS of lean processes.
out=${1:-work/logs/rss.txt}; maxs=0; maxt=0
while true; do
  tot=0
  for p in /proc/[0-9]*; do
    if grep -q "^Name:.*lean$" $p/status 2>/dev/null; then
      r=$(awk '/VmRSS/{print $2}' $p/status 2>/dev/null)
      if [ -n "$r" ]; then tot=$((tot+r)); [ "$r" -gt "$maxs" ] && maxs=$r; fi
    fi
  done
  [ "$tot" -gt "$maxt" ] && maxt=$tot
  echo "$(date +%T) max_single_kb=$maxs max_total_kb=$maxt now_total_kb=$tot avail_kb=$(awk '/MemAvailable/{print $2}' /proc/meminfo)" > "$out"
  sleep 2
done
