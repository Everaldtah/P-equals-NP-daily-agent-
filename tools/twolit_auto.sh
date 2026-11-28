#!/bin/bash
# Usage: tools/twolit_auto.sh <unit e.g. L-meta-58346>   (run from anywhere; fork at ../pequalnp-proofs)
# For "two-lit function of the graph H on n points with mask M ... at most S gates" units (AND/OR/NOT):
# reads n, mask, S from the skeleton, runs promise_sat with 3 solvers in parallel (first SAT wins),
# writes the Lean file, runs pnp.sh check. Set MONO=1 for AND/OR-only statements. TO = seconds (default 600).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
FORK=${FORK:-$HERE/../../pequalnp-proofs}
U=$1; UID_=${U//-/_}
F=$FORK/lean/PEqualNP/Outside/$UID_.lean
[ -f /tmp/skel_$UID_.lean ] || cp "$F" /tmp/skel_$UID_.lean
read N M S < <(python3 - /tmp/skel_$UID_.lean <<'PY'
import re,sys
t=open(sys.argv[1]).read()
S=re.search(r'C\.size ≤ (\d+)',t).group(1)
M=re.search(r'\((\d+) : ℕ\)\.testBit',t).group(1)
N=re.search(r'Fin (\d+)',t).group(1)
print(N,M,S)
PY
)
echo "n=$N mask=$M S=$S"
D=/tmp/tl_$UID_; mkdir -p $D; rm -f $D/*.out
for s in cadical153 glucose4 maplechrono; do
  SYM=1 SOLVER=$s timeout ${TO:-600} python3 $HERE/promise_sat.py twolit $N $M $S > $D/$s.out 2>&1 &
done
until grep -q '^SAT' $D/*.out 2>/dev/null || [ -z "$(jobs -rp)" ]; do sleep 3; done
kill $(jobs -rp) 2>/dev/null
G=$(grep -h '^SAT' $D/*.out | head -1 | sed 's/^SAT //')
[ -z "$G" ] && { echo "NO CIRCUIT FOUND"; cat $D/*.out; exit 1; }
echo "gates: $G"
python3 $HERE/emit_lean.py $UID_ /tmp/skel_$UID_.lean "$G" $N > "$F"
cd $FORK && PNP_MODEL=${PNP_MODEL:-claude-opus-5-5} tools/pnp.sh check $U 2>&1 | tail -3
