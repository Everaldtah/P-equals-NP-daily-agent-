#!/bin/bash
cd /home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs/lean
sudo systemd-run --quiet --scope --collect -p MemoryMax=6815744K --uid=$(id -u) --gid=$(id -g) env HOME=$HOME PATH=$PATH taskset -c 0,1 /usr/bin/time -v timeout 1500 lake env lean $1 > $2 2>&1
echo exit $? >> $2
