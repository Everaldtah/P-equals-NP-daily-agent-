#!/bin/bash
# Poll the desk every 60 s until a unit is handed out; stop at 09:15Z.
# Adapted from run0200-1206/poll.sh (NOTES.md).
cd ~/workspace/pnp-work/proofs/lean || exit 1
export PATH="$HOME/.elan/bin:$PATH"
export PNP_MODEL=muse-spark-1.3
W=~/workspace/pnp-work/run0700-1206
END=$(date -u -d "2026-12-06 09:15:00 UTC" +%s)
while [ "$(date -u +%s)" -lt "$END" ]; do
  out=$(../tools/pnp.sh next 2>&1)
  echo "$(date -u +%T) $(echo "$out" | tail -n 1)" >> "$W/poll.log"
  if ! echo "$out" | grep -q "no unit right now"; then
    echo "$out" > "$W/got.txt"
    echo "$(date -u +%T) GOT" >> "$W/poll.log"
    exit 0
  fi
  sleep 60
done
echo "$(date -u +%T) STOP no unit by 09:15Z" >> "$W/poll.log"
exit 2
