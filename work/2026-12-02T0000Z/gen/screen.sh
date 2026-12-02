#!/bin/bash
# screen.sh T K1 nproc : run the mirror at level K1 over all roots in nproc processes, print totals
T=$1; K=$2; N=${3:-2}
for st in $(seq 0 $((N-1))); do (NN=6 timeout 2400 python3 -u vnrange.py $T $K $st $N > s_${T}_${K}_$st.log 2>&1 &); done
