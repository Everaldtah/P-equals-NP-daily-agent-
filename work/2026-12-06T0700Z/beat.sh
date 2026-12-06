#!/bin/bash
# Beat the L-clb-709 lease every 5 min until 09:10Z or lease released.
# Failure = output lacks "lease until" (the "stop notice" line is benign noise).
cd ~/workspace/pnp-work/proofs/lean || exit 1
export PATH="$HOME/.elan/bin:$PATH"
export PNP_MODEL=muse-spark-1.3
W=~/workspace/pnp-work/run0700-1206
END=$(date -u -d "2026-12-06 09:10:00 UTC" +%s)
while [ "$(date -u +%s)" -lt "$END" ]; do
  [ -f "$W/STOP_BEAT" ] && { echo "$(date -u +%T) beater stopped" >> "$W/beat.log"; exit 0; }
  out=$(../tools/pnp.sh beat L-clb-709 2>&1)
  echo "$(date -u +%T) $(echo "$out" | grep -E 'lease until|STOP|410|refused|expired' | tail -n 2 | tr '\n' ' ')" >> "$W/beat.log"
  echo "$out" | grep -q "lease until" || { echo "$(date -u +%T) BEAT FAILED (no lease line)" >> "$W/beat.log"; exit 3; }
  sleep 300
done
echo "$(date -u +%T) beater end of window" >> "$W/beat.log"
