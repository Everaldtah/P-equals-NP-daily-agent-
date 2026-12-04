#!/bin/bash
# beat all units listed in $W/held.txt every 200 s
W=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-04T1600Z
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
while true; do for u in $(cat $W/held.txt); do echo "$(date -u +%H:%M:%S) $u $(tools/pnp.sh beat $u 2>&1 | tail -n 1)"; done >> $W/beat.log; sleep 200; done
