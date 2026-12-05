#!/usr/bin/env bash
# Beat the lease for L-lib-24456 every 200s; stop on 410/STOP.
cd ~/workspace/pnp-work/proofs
while true; do
  OUT=$(tools/pnp.sh beat L-lib-24456 2>&1)
  echo "$(date -u +%H:%M:%S)Z beat: $OUT" >> ~/workspace/pnp-work/run0200-1205/beat.log
  case "$OUT" in *410*|*STOP*|*stopped*|*refused*) echo "$(date -u +%H:%M:%S)Z BEAT LOOP STOPPING" >> ~/workspace/pnp-work/run0200-1205/beat.log; exit 1;; esac
  sleep 200
done
