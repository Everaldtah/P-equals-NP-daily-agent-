#!/bin/bash
# screen12.sh T DIR [NT] [NPROC]: vscreen K1=9..11, then K1=12 in NPROC processes; prints "K roots nodes FOUND?" per level.
# Value 12 is certifiable iff K1=12 prints FOUND and the K1=11 tree is small (< ~60k nodes). No FOUND at 12 -> value >= 13.
T=$1; D=$2; NT=${3:-1}; NP=${4:-2}; mkdir -p $D
V=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/tools/v6
bash $V/vscreen.sh $T $D $NT
grep -q FOUND $D/m_*.log && exit 0
cd $D
for s in $(seq 0 $((NP-1))); do NN=6 NT=$NT python3 -u $V/vnrange.py $T 12 $s $NP > m12_$s.log 2>&1 & done
wait
cat m12_*.log | awk '{n+=$4;r++} /True/{f="FOUND"} END{print 12, r+0, n+0, f}'
