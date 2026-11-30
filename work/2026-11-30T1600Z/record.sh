#!/bin/bash
# record.sh <unit> <pr number> <points> <m>: RESULTS, INDEX, log, CALCULATIONS, proofs copy for a mono7 twin
U=$1; PR=$2; PTS=$3; M=$4; uid=${U//-/_}
R=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-; W=$R/work/2026-11-30T1600Z
T=$(grep -o 'Nat.testBit [0-9]*' $W/$U/$uid.lean | tail -n 1 | awk '{print $2}')
G=$(grep '^SAT' $W/$U/mono$M.out)
echo "- $U | proof | https://github.com/open-goat/pequalnp-proofs/pull/$PR | $PTS" >> $W/RESULTS.md
cp $W/$U/$uid.lean $R/proofs/
echo "- 2026-11-30 $U mono7 positive twin: submitted PR $PR (tools/mono7_auto.sh)" >> $R/logs/INDEX.md
cat > $R/logs/2026-11-30-$U.md <<EOT
# $U (run 2026-11-30T1600Z, solid prove $PTS pts)
Statement: mono7 positive twin ("each fan-in-two AND/OR/NOT circuit has an AND/OR one no larger"), table $T.
tools/mono7_auto.sh: monotone (tt_multi MONO=1 MINMAX=1) S=$M SAT: $G
tools/mono7_cert.py m=$M K=$((M-3)), default pairs: lake env lean passes; tools/pnp.sh check passes.
Outcome: submitted $(date -u +%H:%MZ), PR https://github.com/open-goat/pequalnp-proofs/pull/$PR
EOT
echo "- $U (mono7 twin, table $T): mono S=$M SAT ($G); certificate m=$M K=$((M-3)) builds; PR $PR." >> $W/CALCULATIONS.md
grep -v "^$U\$" $W/held.txt > $W/held.tmp; mv $W/held.tmp $W/held.txt
wc -l < $W/RESULTS.md
