#!/bin/bash
# beat L-meta-125445 every 180s; log http code + body
LEASE=bcc433e3-6fa7-4231-ac78-b3f4becbeee5
LOG=$HOME/workspace/pnp-work/run2200-1203/beat.log
while true; do
  code=$(curl -s -o /tmp/beat_resp.json -w "%{http_code}" --max-time 30 -X POST "https://pequalnp.com/desk/beat?lease=$LEASE")
  echo "$(date -u +%H:%M:%SZ) beat http=$code $(cat /tmp/beat_resp.json 2>/dev/null | head -c 200)" >> "$LOG"
  if [ "$code" = "410" ]; then echo "$(date -u +%H:%M:%SZ) LEASE DEAD (410)" >> "$LOG"; break; fi
  sleep 180
done
