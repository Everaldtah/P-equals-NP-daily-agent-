#!/bin/bash
LEASE=c7284659-aa18-4348-8edc-17e3c107b1f5
LOG=~/workspace/pnp-work/run2200/beat.log
while true; do
  echo "$(date -u +%H:%M:%SZ) beat: $(curl -s -X POST "https://pequalnp.com/desk/beat?lease=$LEASE")" >> "$LOG"
  sleep 240
done
