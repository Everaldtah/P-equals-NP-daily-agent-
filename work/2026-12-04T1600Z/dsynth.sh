#!/bin/bash
# dsynth.sh DIR T S D [timeout]: depth-bounded exact synthesis with kissat, output DIR/dD_sS.out
W=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/work/2026-12-04T1600Z
cd "$1"; DEPTH=$4 KISSAT=/tmp/kissat/build/kissat timeout ${5:-1800} python3 -u /home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/tools/ge/synth.py 6 $2 $3 > d$4_s$3.out 2>&1
echo "END $(date -u +%H:%M:%S)" >> d$4_s$3.out
