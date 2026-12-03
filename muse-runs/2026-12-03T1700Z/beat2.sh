#!/bin/bash
LEASE=5755db2f-d760-47e8-9acd-e7185123c049
LOG=$HOME/workspace/goals/p-np-daily-work/hidden_files/muse-runs/2026-12-03T1700Z/beat2.log
while true; do
  code=$(curl -s --max-time 30 -o /tmp/beat2_resp.json -w "%{http_code}" -X POST "https://pequalnp.com/desk/beat?lease=$LEASE")
  echo "$(date -u +%H:%M:%SZ) beat http=$code $(head -c 150 /tmp/beat2_resp.json 2>/dev/null)" >> "$LOG"
  if [ "$code" = "410" ]; then echo "$(date -u +%H:%M:%SZ) BEAT 410 STOP" >> "$LOG"; exit 0; fi
  sleep 180
done
