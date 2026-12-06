#!/bin/bash
# poll the desk every 120 s until a unit is handed out; writes got.txt
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
while true; do
  out=$(tools/pnp.sh next 2>&1)
  echo "$(date -u +%T) $(echo "$out" | tail -n 1 | cut -c1-150)" >> "$1/poll.log"
  if ! echo "$out" | grep -q "no unit right now\|paused"; then echo "$out" > "$1/got.txt"; echo GOT >> "$1/poll.log"; exit 0; fi
  sleep 120
done
