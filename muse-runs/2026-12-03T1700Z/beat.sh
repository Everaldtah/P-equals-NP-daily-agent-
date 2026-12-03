#!/bin/bash
# Beat lease 808cd0a5-3f95-4294-af63-7e2c1fe6d92b every 180s; log http code + time.
LEASE=808cd0a5-3f95-4294-af63-7e2c1fe6d92b
LOG=$HOME/workspace/goals/p-np-daily-work/hidden_files/muse-runs/2026-12-03T1700Z/beat.log
while true; do
  code=$(curl -s --max-time 30 -o /tmp/beat_resp_133832.json -w "%{http_code}" -X POST "https://pequalnp.com/desk/beat?lease=$LEASE")
  echo "$(date -u +%H:%M:%SZ) beat http=$code $(cat /tmp/beat_resp_133832.json 2>/dev/null | head -c 200)" >> "$LOG"
  if [ "$code" = "410" ]; then echo "$(date -u +%H:%M:%SZ) BEAT 410 STOP" >> "$LOG"; exit 0; fi
  sleep 180
done
