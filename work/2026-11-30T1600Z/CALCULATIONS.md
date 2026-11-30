# Calculations, run 2026-11-30T1600Z

- 16:10Z carryover L-meta-80622: desk refused (resting_after_expiry), dropped.
- 16:10Z L-clb-212 (¬∃ monotone ≤15 joint table 1981 + complement): lower bound, merged size-11 analogues are 260 KB certificates. Released missing_lemma.
- 16:11Z L-meta-60139 (one NOT saves nothing, 8 vertices): released missing_lemma (lower-bound certificate).
- 16:12Z L-meta-4282 (warmup refute of an "∃ x1 ∀ graphs" statement): released other.

## L-meta-115491 (solid prove 40 pts) and L-meta-115230 (solid prove 42 pts): mono7 positive twins
Statement: ∀ s, HasCircuitSize 7 f s → ∃ C Monotone2, C.size ≤ s ∧ C computes f, for
f = table 312259094634835315764325528921090091008 (115491), 311926108809197985990362472343096836224 (115230).
Method found: merged L_meta_115313.lean (97 KB) proves it by: monotone circuit of m gates; if C has a NOT gate,
binaryCost C (AND/OR gates) < size and a kernel search (searchN 0 K over 128 (true,false) pairs, K=m-3) shows
binaryCost >= m-1 even with free negations. Generator tools/mono7_cert.py reproduces 115313 (diff: only theorem order).
tools/andtype_exact.py n T S: exact SAT for the least number of AND-type gates ((a^p)&(b^q))^r (free NOT).
Test: parity3 needs 6 (5 UNSAT, 6 SAT); x0x1|x2 needs 2.
115491: min terms (bits x6..x0) 0001011 0001101 0001110 0011001 0101001 0110001 0110110 1001001; 49 true points.
 - tt_multi general (AND/OR/NOT counted) S=7: UNSAT (seconds). S=8: unfinished 4 min (glucose), killed.
 - tt_multi MONO=1 MINMAX=1 S=8 UNSAT (<3 min); S=10 SAT: and(4,5) or(3,7) or(2,4) and(1,2) or(6,9) or(0,10) and(8,12) or(1,5) or(11,14) and(13,15), out 16.
115230: min terms x0x1x2, x1x2x3, x0x1x4, x0x3x4, x0x1x5, x0x4x5, x0x4x6; 50 true points.
