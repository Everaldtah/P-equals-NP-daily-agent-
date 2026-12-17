#!/bin/bash
# Polls the desk every 30 min until $1 (HHMM, first argument); stops early when a unit (a lease) comes.
STOP=${1:-1800}
command sleep 1680
W=work/2026-12-17T1600Z
while [ "$(date -u +%H%M)" -lt $STOP ]; do
  t=$(date -u +%H:%M:%SZ)
  r=$(curl -s -m 30 "https://pequalnp.com/desk/next?handle=Everaldtah")
  kind=$(printf '%s' "$r" | python3 -I -c 'import json,sys
try: d=json.load(sys.stdin)
except Exception: print("unparsable"); sys.exit()
print("LEASE" if "lease" in d else d.get("refused") or (d.get("message","")[:60]))')
  echo "$t $kind" >> $W/poll.log
  if [ "$kind" = "LEASE" ]; then printf '%s' "$r" > $W/got.txt; echo GOT; exit 0; fi
  for i in $(seq 180); do [ "$(date -u +%H%M)" -ge $STOP ] && break; command sleep 10; done
done
echo DONE; tail -n 20 $W/poll.log
