#!/bin/bash
# beat every unit in $W/held.txt every 240 s
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
while true; do
  for u in $(cat /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-11-29T1723Z/held.txt 2>/dev/null); do
    PNP_MODEL=claude-opus-5-5 tools/pnp.sh beat $u 2>&1 | tail -n 1 | sed "s/^/$(date -u +%H:%M) $u /"
  done
  sleep 240
done
