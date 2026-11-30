#!/bin/bash
# beats every unit listed in work/.../beat_units.txt every 240 s
cd /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/../pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
while true; do
  for u in $(cat /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-11-30T0800Z/beat_units.txt 2>/dev/null); do
    echo "$(date -u +%H:%M:%S) $u $(tools/pnp.sh beat $u 2>&1 | head -c 120 | tr '\n' ' ')"
  done >> /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-11-30T0800Z/beat.log
  sleep 240
done
