#!/bin/bash
# sarun.sh DIR T S secs seed
cd "$1"; /tmp/sa6 $2 $3 $4 $5 > sa_s$3_seed$5.out 2>&1
