#!/bin/bash
# poll the desk every 300 s until a unit is handed out
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
while true; do
  out=$(tools/pnp.sh next 2>&1)
  echo "$(date -u +%T) $(echo "$out" | tail -n 1)" >> "$1/poll.log"
  if ! echo "$out" | grep -q "no unit right now"; then echo "$out" > "$1/got.txt"; echo GOT >> "$1/poll.log"; exit 0; fi
  sleep 300
done
