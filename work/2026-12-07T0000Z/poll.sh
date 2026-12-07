#!/bin/bash
# poll the desk until a unit is handed out; try the carryover unit first
W="$1"; cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
while true; do
  for args in "${@:2}"; do
    out=$(tools/pnp.sh next $args 2>&1)
    echo "$(date -u +%T) [$args] $(echo "$out" | tail -n 1 | cut -c1-200)" >> "$W/poll.log"
    if ! echo "$out" | grep -qi "paused\|no unit right now\|not leased\|not free"; then echo "$out" > "$W/got.txt"; echo GOT >> "$W/poll.log"; exit 0; fi
    sleep 5
  done
  sleep 290
done
