#!/bin/bash
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
while true; do
  for u in $(cat /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-04T0800Z/held.txt); do
    echo "$(date -u +%H:%M:%S) $u $(tools/pnp.sh beat $u 2>&1 | tail -n 1)"; sleep 3
  done
  sleep 230
done
