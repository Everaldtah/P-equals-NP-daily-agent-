#!/bin/bash
# Usage: tools/rep_auto.sh <unit e.g. L-meta-69849>   (fork at ../pequalnp-proofs)
# For "Side-five table <mask>: an AND/OR[/NOT] circuit of at most k gates ... one row and one column" prove units.
# Reads n, m, mask, S from the skeleton; MONO=1 is set automatically if the statement says Monotone2.
# Runs promise_sat rep with 3 solvers (first SAT wins), writes the Lean file, runs pnp.sh check.
# Env: TO = seconds per solver (default 900); WD = work dir for solver outputs (default /tmp/rep_<uid>).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
FORK=${FORK:-$HERE/../../pequalnp-proofs}
U=$1; UID_=${U//-/_}
F=$FORK/lean/PEqualNP/Outside/$UID_.lean
D=${WD:-/tmp/rep_$UID_}; mkdir -p $D; rm -f $D/*.out
[ -f $D/skel.lean ] || cp "$F" $D/skel.lean
read N M MASK S MONO_ < <(python3 - $D/skel.lean <<'PY'
import re,sys
t=open(sys.argv[1]).read()
S=re.search(r'C\.size ≤ (\d+)',t).group(1)
mk=re.search(r'fun \(i : Fin (\d+)\) \(j : Fin (\d+)\) => Nat\.testBit (\d+)',t)
print(mk.group(1),mk.group(2),mk.group(3),S, 1 if 'Monotone2' in t else 0)
PY
)
echo "n=$N m=$M mask=$MASK S=$S mono=$MONO_"
for s in cadical153 glucose4 maplechrono; do
  MONO=$MONO_ SYM=1 SOLVER=$s timeout ${TO:-900} python3 $HERE/promise_sat.py rep $N $M $MASK $S > $D/$s.out 2>&1 &
done
until grep -q '^SAT' $D/*.out 2>/dev/null || [ -z "$(jobs -rp)" ]; do sleep 3; done
kill $(jobs -rp) 2>/dev/null
G=$(grep -h '^SAT' $D/*.out | head -1 | sed 's/^SAT //')
[ -z "$G" ] && { echo "NO CIRCUIT FOUND"; tail -n 3 $D/*.out; exit 1; }
echo "gates: $G"
python3 $HERE/emit_lean.py $UID_ $D/skel.lean "$G" $((N+M)) > "$F"
cd $FORK && PNP_MODEL=${PNP_MODEL:-claude-opus-5-5} tools/pnp.sh check $U 2>&1 | tail -n 3
