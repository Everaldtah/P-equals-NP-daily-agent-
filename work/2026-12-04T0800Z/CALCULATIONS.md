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
