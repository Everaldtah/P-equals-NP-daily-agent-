# Calculations, run 2026-12-02T0800Z

## L-meta-124975 (hard value, 125 pts): one-NOT 6x6 table 19989399696, value_max 14
Template: least k with (exists fan-in-2 ReadsBack-12 circuit, notCount <= 1, size <= k, representing the 6x6
one-a-side table bit (6i+j) of 19989399696) and (every such circuit has size >= k).
- Mirror search (tools/v6/vnrange.py T 11 st 3, NN=6, 3 processes, 10 s): K1=11: 44 roots, 34481 nodes, all refuted => value >= 12.
- SAT for a 12-gate circuit: tools/promise_sat.py rep 6 6 19989399696 12 (SYM=1; MONO=0 any NOTs, and MONO=1): started 08:05Z.
- Memory test: tools/v6/v6plan.py T 11 1500 (60 decls) + v6file.py (k=12, dummy witness) = 124975/t11.lean (123 KB),
  run like the checker: systemd-run MemoryMax=6.5G, taskset 2 cores, lake env lean (124975/memtest.sh). Started 08:07Z.

## L-meta-19159 (solid prove, 109 pts): gap between general and monotone size on the n x n one-a-side promise > 2n-5
- 19159/sweep.py 3: every 3x3 table up to row/col perms and transpose (24 nonconstant classes), least general size g
  (promise_sat MONO=0) and least monotone m (MONO=1): max m-g = 1 (tables 27, 78, 94, 118, 238, 239, 255). Need 2. Output sweep3.log.
- n=4 non-equality (mask 31710): general 8 (hand: 4 AND, 3 OR, 1 NOT). Monotone: SAT at 11
  [or 0 4, or 1 5, or 2 6, or 8 10, and 8 10, or 3 12, or 7 13, and 9 14, or 9 14, and 11 16, or 15 17] (19159/neq4_m11.log, ~7 min);
  mirror vnrange NN=4 NT=0: K1=8 457 nodes, K1=9 73877 nodes, K1=10 3327117 nodes, all refuted => monotone exactly 11. Gap 3 < 4.
- Released missing_lemma 08:18Z.
