#!/bin/bash
# mono7 positive twin ("Increasing seven-input function with table T: each fan-in-two AND/OR/NOT circuit for it
# has an AND/OR one no larger", ∀ s, HasCircuitSize 7 f s → ∃ C Monotone2 ...): find the least monotone circuit
# size m (tt_multi MONO=1 MINMAX=1, sizes LO..HI in parallel), write the certificate with tools/mono7_cert.py,
# build it with lake env lean. Then copy to the fork and run tools/pnp.sh check / submit by hand.
# Usage: tools/mono7_auto.sh <unit e.g. L-meta-115491> <workdir> [LO HI]
set -u
U="$1"; WD="$2"; LO="${3:-8}"; HI="${4:-12}"
R=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-
F=/home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
uid="${U//-/_}"
sk="$F/lean/PEqualNP/Outside/$uid.lean"
T=$(grep -o 'Nat.testBit [0-9]*' "$sk" | head -n 1 | awk '{print $2}')
[ -n "$T" ] || { echo "no table in $sk"; exit 1; }
grep -q 'HasCircuitSize 7' "$sk" || { echo "not a 7-input unit"; exit 1; }
mkdir -p "$WD"; cd "$WD"
echo "table $T"
for s in $(seq "$LO" "$HI"); do
  (MONO=1 MINMAX=1 timeout 1500 python3 -u "$R/tools/tt_multi.py" 7 "$T" "$s" > "mono$s.out" 2>&1 &)
done
best=""
for i in $(seq 1 300); do
  sleep 5
  for s in $(seq "$LO" "$HI"); do
    if grep -q '^SAT' "mono$s.out" 2>/dev/null; then
      lower=1
      for q in $(seq "$LO" $((s-1))); do grep -q UNSAT "mono$q.out" 2>/dev/null || lower=0; done
      # take the smallest SAT size; try it as soon as it is found (the certificate fails if a smaller one exists)
      if [ -z "$best" ] || [ "$s" -lt "$best" ]; then best=$s; tried=0; fi
    fi
  done
  if [ -n "$best" ] && [ "${tried:-1}" = 0 ]; then
    tried=1
    line=$(grep '^SAT' "mono$best.out")
    gates=$(python3 -c "
import ast,sys
l=sys.argv[1]; g=ast.literal_eval(l[4:l.index(' OUT')]); o=ast.literal_eval(l[l.index('OUT')+4:])
print(';'.join('%s,%d,%d'%x for x in g)); print(o[0])" "$line")
    gl=$(echo "$gates" | head -n 1); ow=$(echo "$gates" | tail -n 1)
    python3 "$R/tools/mono7_cert.py" "$F/lean/PEqualNP/Outside/L_meta_115313.lean" "$uid" "$T" "$gl" "$ow" "$uid.m$best.lean" || exit 1
    echo "m=$best: building"
    (cd "$F/lean" && timeout 1200 lake env lean "$WD/$uid.m$best.lean" > "$WD/build.m$best.log" 2>&1)
    if [ ! -s "build.m$best.log" ]; then
      echo "BUILT m=$best: $WD/$uid.m$best.lean"; cp "$uid.m$best.lean" "$uid.lean"
      ps aux | grep "tt_multi.py 7 $T" | grep -v grep | awk '{print $2}' | xargs -r kill 2>/dev/null
      exit 0
    fi
    echo "m=$best build failed (a smaller circuit, or search too weak): see build.m$best.log"; head -n 5 "build.m$best.log"
  fi
done
echo "gave up"
