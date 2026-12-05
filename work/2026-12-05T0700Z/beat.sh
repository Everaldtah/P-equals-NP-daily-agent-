#!/bin/bash
# Beat the lease every 5 minutes until told to stop (remove beat.keep) or 410.
LEASE=186915fe-8a2b-4abc-8c7d-01fe4c2dd731
touch beat.keep
while [ -f beat.keep ]; do
  sleep 300
  [ -f beat.keep ] || break
  echo "Beat $(date -u +%H:%M:%SZ): $(curl -s -X POST "https://pequalnp.com/desk/beat?lease=$LEASE")" | tee -a beat.log
  if grep -q '"withdrawn": *true' beat.log 2>/dev/null || tail -1 beat.log | grep -q '410'; then
    echo "STOP: lease withdrawn" | tee -a beat.log
    break
  fi
done
echo "Beat loop ended $(date -u)" | tee -a beat.log
