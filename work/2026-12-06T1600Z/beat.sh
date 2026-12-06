#!/bin/bash
# beat a unit every 240 s; stop on STOP / 410 withdrawn
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
U=$1; W=$2
while true; do
  out=$(tools/pnp.sh beat $U 2>&1)
  echo "$(date -u +%T) $U $(echo "$out" | grep -E 'lease until|STOP|410|withdrawn|error' | head -2 | tr '\n' ' ')" >> $W/beat.log
  if echo "$out" | grep -qE 'STOP|withdrawn'; then echo "STOPPED $U" >> $W/beat.log; exit 0; fi
  sleep 240
done
