#!/bin/bash
# poll the desk every 300 s until it hands out a unit; answer in poll.log, flag file got
W=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-01T0800Z
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
rm -f $W/got
while true; do
  sleep 240
  echo "== $(date -u)" >> $W/poll.log
  out=$(tools/pnp.sh next 2>&1)
  echo "$out" | tail -n 30 >> $W/poll.log
  if ! echo "$out" | grep -q "no unit right now"; then echo "$out" > $W/got; exit 0; fi
done
