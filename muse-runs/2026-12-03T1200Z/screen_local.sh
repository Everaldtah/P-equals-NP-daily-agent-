#!/bin/bash
# Local adaptation of tools/v6/screen12.sh (runner paths replaced by this VM's paths).
T=$1; D=$2; NT=${3:-1}; NP=${4:-4}
V=/home/hatch/workspace/pnp-work/agent/tools/v6
PY=/home/hatch/workspace/pnp-work/venv/bin/python
mkdir -p "$D"; cd "$D"
for K in 9 10 11; do
  NN=6 NT=$NT timeout 400 $PY -u $V/vnrange.py $T $K 0 1 > m_$K.log 2>&1
  awk -v K=$K '{n+=$4;r++} /FOUND/{f="FOUND"} END{print K, r+0, n+0, f}' m_$K.log
  grep -q FOUND m_$K.log && exit 0
done
for s in $(seq 0 $((NP-1))); do NN=6 NT=$NT timeout 900 $PY -u $V/vnrange.py $T 12 $s $NP > m12_$s.log 2>&1 & done
wait
cat m12_*.log | awk '{n+=$4;r++} /True/{f="FOUND"} END{print 12, r+0, n+0, f}'
