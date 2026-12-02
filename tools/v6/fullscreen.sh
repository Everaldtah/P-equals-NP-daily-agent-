#!/bin/bash
# fullscreen.sh T DIR : vscreen (K1=9..11) then K1=12 in 4 processes; prints K1=11 nodes, K1=12 nodes and FOUND if any.
T=$1; D=$2; V=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/tools/v6
bash $V/vscreen.sh $T $D 1
cd $D; grep -q FOUND m_*.log && { echo FOUND_LOW; exit 0; }
for st in 0 1 2 3; do NN=6 NT=1 timeout 900 python3 -u $V/vnrange.py $T 12 $st 4 > m12_$st.log 2>&1 & done
wait
echo "K1=12 roots $(cat m12_*.log | grep -c '') nodes $(awk '{n+=$4} END{print n}' m12_*.log) $(grep -l FOUND m12_*.log)"
