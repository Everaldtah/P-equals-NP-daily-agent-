#!/bin/bash
# poll the desk every 120 s until it hands out a unit; answer in $W/got
W=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-01T1600Z
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
rm -f $W/got
while true; do
  r=$(PNP_MODEL=claude-opus-5-5 tools/pnp.sh next 2>&1)
  echo "$(date -u +%H:%M:%S) $(echo "$r" | head -n 1 | head -c 200)" >> $W/poll.log
  if echo "$r" | grep -q "^UNIT"; then echo "$r" > $W/got; exit 0; fi
  sleep 120
done
