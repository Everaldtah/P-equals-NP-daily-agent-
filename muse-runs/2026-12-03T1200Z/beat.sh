#!/bin/bash
LEASE=a167915e-4af5-45af-85d6-fa329ae98d5a
LOG=/home/hatch/workspace/goals/p-np-daily-work/hidden_files/muse-runs/2026-12-03T1200Z/beat.log
while true; do
  CODE=$(curl -s --max-time 30 -o /tmp/beat_resp.json -w "%{http_code}" -X POST "https://pequalnp.com/desk/beat?lease=$LEASE")
  echo "$(date -u +%H:%M:%S)Z beat http=$CODE $(head -c 200 /tmp/beat_resp.json)" >> "$LOG"
  sleep 180
done
