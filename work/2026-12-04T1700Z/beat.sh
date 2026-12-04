#!/bin/bash
# Beat loop for L-lib-16885 lease 9dd2c017-5b8f-4a4c-8a58-fb4a04760959
LEASE=9dd2c017-5b8f-4a4c-8a58-fb4a04760959
LOG=/home/hatch/workspace/pnp-work/agent/work/2026-12-04T1700Z/beat.log
while true; do
  echo "$(date -u +%FT%TZ) $(curl -s -X POST "https://pequalnp.com/desk/beat?lease=$LEASE" -w ' HTTP %{http_code}')" >> "$LOG"
  sleep 200
done
