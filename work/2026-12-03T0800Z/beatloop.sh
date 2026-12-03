#!/bin/bash
# beats every unit listed in held.txt every 240 s
W=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-03T0800Z
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
while true; do
  for u in $(cat $W/held.txt 2>/dev/null); do
    echo "$(date -u +%H:%M:%S) $u $(tools/pnp.sh beat $u 2>&1 | tail -n 1)" >> $W/beat.log
    sleep 3
  done
  sleep 240
done
