#!/bin/bash
# beat.sh UNIT : renew the lease every 240 s until the file STOPBEAT_<unit> exists
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
while [ ! -f /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-02T0800Z/STOPBEAT_$1 ]; do
  bash tools/pnp.sh beat $1 >> /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-02T0800Z/beat_$1.log 2>&1
  for i in $(seq 24); do [ -f /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-02T0800Z/STOPBEAT_$1 ] && exit 0; sleep 10; done
done
