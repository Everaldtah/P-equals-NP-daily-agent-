#!/bin/bash
# beat.sh UNIT: renew the lease every 240 s
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
while true; do date -u; tools/pnp.sh beat "$1" 2>&1 | tail -n 2; sleep 240; done
