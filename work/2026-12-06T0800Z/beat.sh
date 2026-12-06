#!/bin/bash
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
while [ -f "$2/beat.on" ]; do echo "$(date -u +%T) $(tools/pnp.sh beat $1 2>&1 | tail -n 1)" >> "$2/beat.log"; sleep 240; done
