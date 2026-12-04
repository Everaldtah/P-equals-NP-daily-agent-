#!/bin/bash
# auto13.sh UNIT T DIR [TEMPLATE] : 6x6 value unit (any-NOT by default) at value 13, end to end.
#  1. plans.py T 12 -> DIR/plans12.json (stop if any root fails: 13 is not certifiable this way)
#  2. mn2_sat.py T 13 K for K = 5 6 7 8 in parallel (kissat), first SAT wins (others killed)
#  3. fin6.sh UNIT TEMPLATE DIR/plans12.json 13 "<gates>" DIR/fin  (gen + pnp.sh value + check + submit)
# env: TO=seconds per SAT run (default 5400), KS="5 6 7 8". One-NOT units: TEMPLATE=.../V_meta_124972__k13.lean and
# add MAXNOT=1 to the environment (mn2_sat reads it).
set -u
U="$1"; T="$2"; D="$3"
F=/home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs/lean/PEqualNP/Outside
TPL="${4:-$F/V_meta_125233__k13.lean}"
H=$(cd "$(dirname "$0")" && pwd)
export KISSAT=${KISSAT:-/tmp/kissat/build/kissat}
mkdir -p "$D"; cd "$D" || exit 1
if [ ! -s plans12.json ]; then
  python3 "$H/plans.py" "$T" 12 > plans12.json 2> plans12.err
fi
tail -n 1 plans12.err
grep -q "fails 0" plans12.err || { echo "PLANS FAIL: 13 not certifiable"; exit 1; }
for K in ${KS:-5 6 7 8}; do
  ( CNF=$PWD/m2k$K.cnf timeout ${TO:-5400} python3 -u "$H/mn2_sat.py" "$T" 13 $K > m2k$K.out 2>&1 ) &
  echo $! >> sat.pids
done
until grep -q "^SAT" m2k*.out 2>/dev/null; do
  sleep 10
  n=$(grep -l "UNSAT\|ENDED" m2k*.out 2>/dev/null | wc -l); [ "$n" -ge $(echo ${KS:-5 6 7 8} | wc -w) ] && break
  [ -z "$(jobs -r)" ] && break
done
G=$(grep -h "^SAT" m2k*.out | head -n 1 | sed 's/^SAT //')
# stop the other searches (python parents first, then their kissat children)
for f in m2k*.cnf; do
  [ -e "$f" ] || continue
  p=$(pgrep -f "kissat.*$PWD/$f"); [ -n "$p" ] && { kill $(ps -o ppid= -p $p) 2>/dev/null; kill $p 2>/dev/null; }
done
[ -n "$G" ] || { echo "NO CIRCUIT"; exit 1; }
echo "CIRCUIT $G"
bash "$H/fin6.sh" "$U" "$TPL" "$PWD/plans12.json" 13 "$G" "$PWD/fin"
