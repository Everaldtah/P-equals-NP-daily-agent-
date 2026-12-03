#!/bin/bash
# usage: beat.sh UNIT  -- beats every 240 s until the file W/stopbeat_UNIT exists
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
D=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-03T1600Z
while [ ! -f $D/stopbeat_$1 ]; do tools/pnp.sh beat $1 >> $D/beat_$1.log 2>&1; for i in $(seq 24); do [ -f $D/stopbeat_$1 ] && exit 0; sleep 10; done; done
