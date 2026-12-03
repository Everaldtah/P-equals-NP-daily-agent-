#!/bin/bash
# K1=12 in 4 lanes, long timeout; rerun of screen12's K=12 phase (lanes timed out at 900s with 0 roots done).
T=440455019; V=/home/hatch/workspace/pnp-work/agent/tools/v6; PY=/home/hatch/workspace/pnp-work/venv/bin/python
for s in 0 1 2 3; do NN=6 NT=1 timeout 7200 $PY -u $V/vnrange.py $T 12 $s 4 > m12_$s.log 2>&1 & done
wait
cat m12_*.log | awk '{n+=$4;r++} /True/{f="FOUND"} END{print 12, r+0, n+0, f}'
