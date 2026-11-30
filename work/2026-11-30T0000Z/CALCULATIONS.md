# Calculations, run 2026-11-30T0000Z

## L-meta-89156 (solid refute, 48 pts)
Statement: ¬ (∀ s, HasCircuitSize 6 f s → ∃ monotone fan-in-2 AND/OR circuit of size ≤ s for f), f = 6-input table
4008241320 * 2^32 + 3934840960 (bit index Σ x_i 2^i). I.e. NOT gates save at least one gate for f.
Minterms (by hand from the table): 012 013 023 123 014 034 015 025 1245 1345.
Searches: tools/tt_exact.py (new; exact synthesis over all 64 inputs, gates AND/OR (a<b) and with MONO=0 NOT(a),
every non-output gate used), cadical153, one run per S, timeout 1500 s:
- tt_exact MONO=1 S=8: UNSAT (<1 min). MONO=0 S=8: UNSAT. S=9 runs of both killed after 6 min (switched encoding).
- By hand: f = x0x1(x2+x3+x4+x5) + x0(x2x3+x3x4+x2x5) + x1(x2x3 + x4x5(x2+x3)): naive monotone circuit 16 gates.
- New tools/genmono_tt.py, tools/gennot_tt.py: the fork's genmono.py / gennot.py (CNFs that mirror Lean Link.enc /
  LinkN.enc2) with a truth table instead of an edge list. Files work/.../L-meta-89156/{m,n}<S>.cnf.
  gennot_tt 6 8 (all 64 rows): 7200 vars, 25720 clauses: cadical UNSAT in 60 s => every AND/OR/NOT circuit has >= 9 gates.
  genmono_tt 6 9 rows: 8910 vars, 9028 clauses; m10: 9840/10452; n9: 8100/31231 (cadical started 00:17Z).
  Results: n9 (general <= 9) UNSAT in 988 s => general size >= 10. m10 (monotone <= 10) unfinished 1800 s (seed 0), 368 s (seed 7);
  m11 unfinished ~20 min; n10 unfinished 37 min; n11 unfinished 1133 s. Released missing_lemma 00:54Z.

## L-meta-20290 (hard prove, 223 pts)
Statement: RepSizeAtMost (fun u v : Fin 8 => testBit 525294032877098160 (8u+v)) 24 (AND/OR, one-a-side promise).
Table (rows u, cols v): r0 {4,5,7} r1 {2,4,7} r2 {0,2,6} r3 {3,6,7} r4 {0,1,5} r5 {3,4,5} r6 {1,3,6} r7 {0,1,2}: 3-regular, 24 edges.
By hand: 2x2 rectangles {0,1}x{4,7} {0,5}x{4,5} {2,7}x{0,2} {3,6}x{3,6} {4,7}x{0,1}; row star with shared column pairs = 28 gates.
Cost model: product (Ar u Bc)&(Br u Ac) covers Ar x Ac.. two rectangles; cost = shared OR circuit for operands + 2k-1.
- promise_sat rep 8 8 mask 24 (MONO=1 SYM=1), cadical153 and maplechrono: 4248 vars, 4,004,775 clauses, started 00:52Z.
- tools/rect_prod_ls.py (new: random rectangle cover + pairing + Paar shared ORs, local search), 30 iters seed 1, 100 s: 28, 26, 25.
