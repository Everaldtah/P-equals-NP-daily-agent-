#!/bin/bash
# runcad.sh name : cadical on name.cnf, result to name.res
C=/tmp/cad/src/build/cadical
s=$(date +%s); timeout ${TO:-1800} $C -q --seed=${SEED:-0} $1.cnf > $1.out 2>&1; r=$?; echo "$1 exit=$r time=$(( $(date +%s)-s ))s" > $1.res
