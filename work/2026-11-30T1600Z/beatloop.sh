#!/bin/bash
# beats every unit listed in work/.../held.txt every 240 s
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
while true; do
  for u in $(cat /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-11-30T1600Z/held.txt); do
    echo "$(date -u +%H:%M) $u $(tools/pnp.sh beat $u 2>&1 | head -n 1)"
  done
  sleep 240
done
