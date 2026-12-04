#!/bin/bash
# pairloop.sh A B tag [SA SB]: (sizes default 7 and 6) repeatedly find a 7-gate circuit for A (sa6, new seed), then exact-synthesise B in 6 new gates
# on top of it (synth.py FIXED). Logs every attempt to pair_<tag>.log; stops on SAT.
A=$1; B=$2; tag=$3; cd /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-04T1600Z/98963
for seed in $(seq 100 999); do
  c=$(timeout 60 /tmp/sa6 $A ${4:-7} 8 $seed | grep ^SAT | cut -c5-)
  [ -z "$c" ] && continue
  grep -qF "$c" pair_$tag.log 2>/dev/null && continue
  r=$(FIXED="$c" KISSAT=/tmp/kissat/build/kissat timeout 300 python3 /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/tools/ge/synth.py 6 $B ${5:-6} | tail -n1)
  echo "$seed | $c | $r" >> pair_$tag.log
  case "$r" in SAT*) echo FOUND >> pair_$tag.log; exit 0;; esac
done
