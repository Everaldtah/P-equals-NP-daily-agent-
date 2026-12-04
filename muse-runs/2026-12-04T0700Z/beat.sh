#!/bin/bash
# Beat the L-meta-134170 lease every 5 minutes until killed.
cd ~/workspace/pnp-work/proofs
LOG=~/workspace/pnp-work/agent/work/2026-12-04T0700Z/beat.log
while true; do
  echo "$(date -u +%FT%TZ) beat:" >> "$LOG"
  PNP_MODEL=muse-spark-1.3 tools/pnp.sh beat L-meta-134170 >> "$LOG" 2>&1
  echo "rc=$?" >> "$LOG"
  sleep 300
done
