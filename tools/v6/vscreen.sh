#!/bin/bash
# vscreen.sh T DIR [NT] : mirror search levels 9..11 (one process) and print "K roots nodes FOUND?"; NN=6.
T=$1; D=$2; NT=${3:-1}; mkdir -p $D; cd $D
V=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/tools/v6/vnrange.py
for K in 9 10 11; do
  NN=6 NT=$NT timeout 400 python3 -u $V $T $K 0 1 > m_$K.log 2>&1
  awk -v K=$K '{n+=$4;r++} /FOUND/{f="FOUND"} END{print K, r+0, n+0, f}' m_$K.log
  grep -q FOUND m_$K.log && break
done
