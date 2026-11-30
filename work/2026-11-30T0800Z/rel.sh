#!/bin/bash
# usage: rel.sh <unit> <reason> "<one-line note>"
R=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-
cd $R/../pequalnp-proofs; export PNP_MODEL=claude-opus-5-5
tools/pnp.sh release $1 $2 2>&1 | grep -E '"reason"|error'
printf "\n## $1\n- $3 Released $2.\n" >> $R/work/2026-11-30T0800Z/CALCULATIONS.md
printf "# $1 (2026-11-30, run 0800Z)\n$3\nOutcome: released $2.\n" > $R/logs/2026-11-30-$1.md
echo "- 2026-11-30 $1: released $2 ($3)" >> $R/logs/INDEX.md
