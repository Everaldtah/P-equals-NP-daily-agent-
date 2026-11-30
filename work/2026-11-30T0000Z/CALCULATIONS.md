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
- rect_prod_ls seeds 2,3 (no augmentation) and 4,5 (AUG=0.3), ~5-10 min each: best 25 every time. A 25-gate circuit (seed 3):
  ORs: x2y5, x0y0, x7y4, y3y6, {x7y3y4}, {x4? ...} (full list in work/.../L-meta-20290/ls_3.out line "394 25"); products
  (x2|y5)&(x0|x4|y0|y6), (x5|y2)&(x1|x2|x7|y3|y4|y5), (x0|x1|y0|y1)&(x4|x7|y4|y7), x3&(y3|y6|y7), x6&(y1|y3|y6): 16 OR + 5 AND + 4 OR.
- Pure AND-of-crosses (complement covered by zero rectangles; work/.../zero_cross.py): best 38. Useless.
- tools/rest_sat.py (new): fixed product (x0|x1|y0|y1)&(x4|x7|y4|y7) (7 gates) + 16 new gates + 1 OR = 24: 30480 vars,
  1.3M clauses, cadical153 + glucose4 started 01:07Z.
- tools/layered_sat.py (new): exact SAT for the shape OR-layer (G gates) -> k products -> OR tree, size G+2k-1.
  G=16 k=5 (=25, known SAT) unfinished 200 s without symmetry breaking; added SB (c<d, c_p nondecreasing, OR gates used).
  Runs: (15,5) and (13,6) without SB from 01:13Z; (15,5) and (16,5) with SB from 01:20Z.
- layered_sat with SB: (16,5) SAT in about 4 min (25 gates; emitted with emit_lean.py to a test file stating 25: builds, 37 s).
  (15,5), (13,6), (17,4) [= 24] started 01:20-01:24Z.
- rest_sat fixed (x0|x1|y0|y1)&(x4|x7|y4|y7) + 16: cadical unfinished after 30 min (killed 01:36Z).
- layered_sat env VG (masked groups: products in group h are ANDed with a mask cross, +1 gate per group): tested on a 4x4.
  VG=1 (14,5) [= 24] started 01:36Z.
- layered (15,5) SB cadical153: unfinished at 1800 s (01:50Z). Restarted with SOLVER=maplechrono 01:58Z.
- Final status at the pause (02:18Z): layered (13,6) SB cadical: unfinished 2400 s; (17,4): unfinished 2400 s; VG=1 (14,5): unfinished
  2400 s; (15,5) maplechrono: unfinished 20 min (killed). No 24-gate circuit found. Automorphism group of the table (row/col perms): order 2.
  Released out_of_time 02:18Z; carry-over written to logs/CARRYOVER.md.

## L-meta-87026 (solid refute, 34 pts): same mono6 template as 89156; released missing_lemma at once (01:19Z). No calculation.
## L-meta-8949 (hard prove, 224 pts): C4-free two-level step. By hand: P4 (3 edges, cover 2, least circuit 4): 5 <= 5;
   C6 (6 edges, cover 3, star-pair circuit 8): 9 <= 9. Released missing_lemma (01:42Z).

Results this run: none (RESULTS.md has no lines).

## L-meta-48502 (solid prove, 57 pts), taken 02:19Z
Statement: ∀ s, HasCircuitSize 6 f s → ∃ Monotone2 C, C.size ≤ s ∧ C computes f; f = table 4276677320*2^32+3940608128.
Minterms: 012 013 023 123 024 124 034 015 125 035 1345 2345.
cadical (work/.../L-meta-48502/{m,n}<S>.cnf, runcad.sh): m7 UNSAT 2 s, m8 UNSAT 32 s, n7 UNSAT 4 s, n8 UNSAT 37 s; m9 unfinished 5 min.
=> general size >= 9, monotone size >= 9. Released out_of_time 02:26Z.

## L-meta-94488 (hard value, 101 pts): taken 02:26Z, released out_of_time 02:27Z, no calculation (pause).

## L-meta-85335 (solid prove, 36 pts), taken 02:27Z
f = table 4007717024*2^32+3967854720. cadical (work/.../L-meta-85335): m7 UNSAT 2 s, m8 UNSAT 35 s, n7 UNSAT 5 s, n8 UNSAT 50 s, m9 unfinished 270 s.
Released out_of_time 02:33Z.
Results this run: none.
