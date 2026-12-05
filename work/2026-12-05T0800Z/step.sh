#!/bin/bash
# record the held sketch unit $1, then (if < 10 results) take the next unit
W=work/2026-12-05T0800Z
date -u; tools/sketch_record.sh "$1" $W 2>&1 | tail -2
n=$(wc -l < $W/RESULTS.md); echo "RESULTS $n"
[ "$n" -ge 10 ] && exit 0
date -u; cd ../pequalnp-proofs && export PNP_MODEL=claude-opus-5-5 && tools/pnp.sh next 2>&1 | tee -a ../P-equals-NP-daily-agent-/$W/next.log | grep -v "stop notice" | grep "UNIT\|SKETCH\|TERMS"
