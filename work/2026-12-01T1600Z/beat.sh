#!/bin/bash
# beats every unit listed in $1 (file) every 240 s
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
while true; do for u in $(cat "$1"); do PNP_MODEL=claude-opus-5-5 tools/pnp.sh beat $u >> "$1.log" 2>&1; done; sleep 240; done
