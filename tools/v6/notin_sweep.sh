#!/bin/bash
# notin_sweep.sh T S TO DIR k1 k2 ...: for each input k, monotone SAT of S gates with the extra input NOT x_k
# (promise_sat NOTIN=k MONO=1 SYM=1), timeout TO s each. A SAT line gives a one-NOT circuit of S+1 gates:
# prepend "not k" to the gate list (wire numbers already match). Logs DIR/notin_k.out.
T=$1; S=$2; TO=$3; D=$4; shift 4; mkdir -p $D
P=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/tools/promise_sat.py
for k in "$@"; do
  NOTIN=$k MONO=1 SYM=1 timeout $TO python3 -u $P rep 6 6 $T $S > $D/notin_$k.out 2>&1
  echo "k=$k $(grep -E '^SAT|^UNSAT' $D/notin_$k.out | head -c 300)"
  grep -q '^SAT' $D/notin_$k.out && break
done
