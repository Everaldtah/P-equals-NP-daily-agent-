#!/bin/bash
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
while true; do
  for u in $(cat /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-02T0000Z/held.txt); do date -u >> /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-02T0000Z/beat.log; tools/pnp.sh beat $u >> /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-02T0000Z/beat.log 2>&1; done
  sleep 240
done
