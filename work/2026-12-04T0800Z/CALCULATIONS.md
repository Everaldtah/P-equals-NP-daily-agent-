# Calculations, run 2026-12-04T0800Z

## L-meta-134170 (hard prove, 12490 pts; lease 9af25de7, issued 07:04:19Z by this handle, handed back by `next`)
Statement: exists C, FanInTwo C, ReadsBack 12 C, notCount C <= 1, C.size <= 14, Represents (fun i j => testBit 7677270100 (6i+j)) C.
Table (row i: cols j = 0..5):
```
001010
100001
101110
011001
100100
111000
```
Known: monotone 16 (desk). Run 22: MAXNOT=1 promise_sat S=14 unfinished (65 min), NOTIN sweep timed out.
- 08:07Z `MAXNOT=1 KISSAT=/tmp/kissat/build/kissat CNF=134170/kK.cnf python3 tools/v6b/mn2_sat.py 7677270100 14 K`, K=6,7
  (5018 vars / 35200 clauses at K=7).

## L-meta-125002 (hard value, 14400 pts; lease fe96a8b8, issued 08:07:02Z)
Statement: six-by-six table 13007514466 needs exactly VALUE AND/OR/NOT gates, at most one NOT (value_max 16).
13 certifiable (work/2026-12-03T1600Z/125002/plans12.json). Earlier: K=5 UNSAT, K=6..8 unfinished 50 min (seed default).
- 08:07Z `SEED=7 MAXNOT=1 KISSAT=... python3 tools/v6b/mn2_sat.py 13007514466 13 K`, K=6,7.

## L-meta-136967 (solid refute, 53 pts; lease f215a98b, taken 08:12Z)
Statement: ¬ (∀ t, HasCircuitSize 10 f t → 19 ≤ t), f = OR of the 14 edges 0-1 0-4 1-8 2-5 2-6 3-8 3-9 4-5 4-7 5-8 6-7 6-9 7-9 8-9
(C4-free). Needs a fan-in-2 AND/OR/NOT circuit of <= 18 gates.
- Minimum vertex cover (136967/vc.py, exhaustive): 6, e.g. {0,2,4,6,8,9}. Star construction: E + vc - 1 = 14 + 6 - 1 = 19.
- By hand: two vertices of a C4-free graph share <= 1 neighbour, so no OR-term of 2+ vertices can be ANDed with two
  different vertices; (x_a ∨ B) ∧ (A ∨ x_b) tricks need a C4. No monotone saving found by hand.
- 08:14Z `nice cgp.py 10 T 18 1400 seed` seeds 1, 2 (T in 136967/T.txt).
- cgp.py seeds 1, 2 (08:14-08:33Z, nice): no 18-gate circuit (no SAT line). Lean template checked with the 19-gate star
  circuit (136967/star19.txt, test19.lean with bound 20): builds, 3:39 wall on a loaded machine. Emitter: 136967/emit.py.
- Released statement_seems_false 08:33Z (E + vc - 1 = 19 looks tight for C4-free graphs).

## L-lib-16394 (solid prove, 130 pts; lease ba4d0b06, 08:30Z)
Statement: HasCircuitSize 6 (testBit 18226156010929672287 (tableIndex x)) 12; known 13.
Table 30 ones; x0 negative-unate (f|x0=1 <= f|x0=0); 16-bit slices by (x4,x5): 0x505f 0x5c50 0x5053 0xfcf0.
- 08:30Z cgp.py 6 T 12 1150 5; 08:33Z `KISSAT=... synth.py 6 T 12`.
- By hand: f = x2 ? (¬x0 ∨ x4x5) : g0, g0(x1,x3,x4,x5) = x4 ? x1x3 : ¬(x3 ∨ x1x5) (table 33155 on inputs x1,x3,x4,x5).
  f = (x2 ∨ g0) ∧ (¬(x0x2) ∨ x4x5) = 6 gates + g0. synth.py 4 33155 S: S=5 UNSAT, S=6 UNSAT, S=7 SAT
  (and 0 1;and 0 3;or 1 5;and 2 4;or 2 6;not 8;or 7 9) -> 13 gates total, the known bound. 12 needs sharing.

## L-meta-136382 (solid prove, 75 pts) 08:56Z
Lower bound: every AND/OR/NOT fan-in-2 circuit for a 10-vertex C4-free edge function needs >= 17. No certificate generator
(merged siblings L_meta_136168/136204/136254 are 260-520 KB). Released missing_lemma at once.

## L-lib-18772 (solid prove, 30 pts; lease f9be5ec7, 09:01Z)
Statement: colour counts for the two-block chain 2- 3- 3+ 6- / 2- 5+ 5+ 5- (closed computation, see logs).
- `python3 18772/chk.py "[[(2,2),(3,2),(3,1),(6,2)],[(2,2),(5,1),(5,1),(5,2)]]"` -> [1375, 4730, 3960] [1, 2, 1] (matches).
- Lean: proof `decide +kernel`; lake env lean 21 s, pnp.sh check passed. PR 175096.

## L-lib-17307 (solid prove, 104 pts; lease 7502ef42, 09:05Z)
Statement: HasCircuitSize 6 (testBit 143745400283529214 (tableIndex x)) 12; known 13. Table 43 ones; x5 negative-unate.
- 09:05Z cgp.py 6 T 12 1400 seeds 1, 2 (L=60); 09:06Z `KISSAT=... synth.py 6 T 12`.

## L-lib-17019 (solid prove, 104 pts; lease 7cdf3717, 09:06Z)
Statement: HasCircuitSize 6 (testBit 18446738553245149708 (tableIndex x)) 12; known 13. 42 ones; x0, x4 positive-unate.
- By hand: f = x5∧(x0∨x2∨x4) ∨ x1∧¬(x2∨x3∨x5) ∨ x0∧(x4 ∨ x3∧¬(x1x2)) (checked by chunks x4,x5): 14 gates as written.
- 09:07Z cgp.py 6 T 12 1400 seeds 1, 2 (L=60).

## L-meta-136805 (solid refute, 178 pts; lease 2e320446, 09:21Z)
Statement: ¬ (∀ t, HasCircuitSize 10 f t → 18 ≤ t), f = edge function of 0-4 0-7 1-5 1-6 2-4 2-9 3-8 3-9 4-5 5-8 6-7 6-9 7-9 8-9.
- Min vertex cover 5 ({1,4,7,8,9}) -> star 14+5-1 = 18; need 17.
- Small C4-free graphs, exact synthesis at star-1 (`136805/small.py`, synth.py): C5 (star 7), P5 (5), C6 (8), C5+pendant (8),
  triangle+path (7): all UNSAT at star-1. The star bound E+vc-1 is tight on every small case.
- Released statement_seems_false 09:24Z.

## L-meta-137057 (solid refute, 148 pts; 09:22Z)
Statement: some fan-in-2 AND/OR/NOT circuit for the 15-edge C4-free graph 0-2 0-3 1-4 1-8 2-5 2-8 3-7 3-9 4-6 4-9 5-6 5-8
6-9 7-8 7-9 has < 20 gates. Min vertex cover 6 -> star 15+6-1 = 20 = the bound. Released statement_seems_false (as 136805).
