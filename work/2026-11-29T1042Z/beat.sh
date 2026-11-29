#!/bin/bash
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
while true; do sleep 240; tools/pnp.sh beat "$1" >> "$2" 2>&1; done
