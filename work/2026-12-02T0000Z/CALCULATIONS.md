# Calculations, run 2026-12-02T0000Z

## L-meta-124683 (hard value, 131 pts)
Statement: least k (<= 15) such that some fan-in-2 AND/OR/NOT circuit with <= 1 NOT, reading back over 12 inputs,
of size <= k represents the 6x6 one-a-side table 1567445865, and every such circuit has size >= k.
Table (row i = x_i, column j = y_j, bit 6i+j):
  100101 / 101100 / 101010 / 110110 / 101110 / 100000   (18 ones, 18 zeros; column 0 all ones)
- Merged siblings (e.g. V_meta_124706__k11.lean) are kernel backward searches over P = (#ones)(#zeros) = 324
  (true,false) point pairs. gen/v6gen.py reproduces their constants (bigNat_0..15) byte for byte for table 2617310191.
  gen/v6file.py writes the whole file from the sibling template (table, k, witness, chunking of the root search).
- Build tests of the regenerated sibling (k=11): one decide over all ROOTS: 2:10, max RSS 8.46 GB (over the 6.5 GB limit);
  one decide per root (14 roots): 3:21, RSS 6.53 GB; the merged file (deeper chunks): 4:59, RSS 4.44 GB.
- SAT (tools/promise_sat.py rep 6 6 1567445865 S, SYM=1): general S=10, 11 unfinished after 11 min (killed);
  S=12 general, mono 12/13/14 running.
- gen/v6search.py: exact Python mirror of the file's kernel search (kidsL/nopt/ROOTS). Checked on the sibling table 2617310191,
  K1=10: 14 roots (same as the merged file), root 6 expands to 55 children, its children 6 and 20 to 36 and 38 (same as rk1/rk2/rk3).
- gen/v6value.py 1567445865 11: 39 roots, all False (32079 nodes, ~10 s): no circuit of <= 11 gates (any number of NOTs). Value >= 12.
- 00:35Z SAT runs killed (the mirror search replaces them; mono 12/13/14 gave nothing in 20-28 min).
- gen/v6value.py 1567445865 12 (+ v6one.py for roots 43-48 in parallel): 49 roots, all refuted; 7,085,024 search nodes
  (root 42 alone about 6.8M, root 48 176k). So no circuit of <= 12 gates: value >= 13 (value_max 15).
  The kernel proof at K1 = 12 would replay >= 7M nodes; at the measured ~165 nodes/s that is about 12 hours: far over the
  20-minute check. 00:48Z released L-meta-124683 out_of_time.
- Kernel timing test (gen/t12.lean, K1=11, one decl per root, root 37 = 30804 nodes): type checking 187 s.

## L-meta-124347 (hard value, 131 pts), taken 00:43Z with next --another
Statement: least k <= 22 with a Monotone2 (AND/OR, fan-in <= 2) circuit of size <= k representing 6x6 table 10131517891.
Table rows: 110000 / 111000 / 110101 / 000111 / 110110 / 100100.
- Merged monotone siblings (V_meta_124348__k16.lean etc., ~490 KB) use a different, sharded certificate format (no generator here).
- Mirror search with NT=false (gen/v6one.py, NT=0): one root (all 12 inputs). K1=11: 401 nodes, refuted; K1=12: 89052 nodes, refuted.

## L-lib-6423 (solid prove, 30 pts): 6-bit table low 2165041984 high 3391077739 = union of <= 15 subcubes
- L-lib-6423/cover.py (pysat, maximal inside cubes, set cover with at-most-K): 32 ones, 92 inside cubes, 28 maximal.
  K=15 UNSAT, 14 UNSAT, 13 UNSAT; K=16 SAT (16 cubes listed in the log). Least cover = 16 > 15: statement false.
- fool.py: a fooling set of 16 true points, no two in a common inside cube: [8,13,14,16,19,31,32,35,37,38,42,44,50,52,57,62].
- 00:50Z released statement_seems_false. `next --unit L-lib-6424/6422` (twin guess): desk answered another unit.
- Proof format check (scratch t6423.lean, same table with bound 16): `refine ⟨{![..],..}, by decide, ?_⟩; decide` builds in 52 s.
  Tool: tools/cube_cover_emit.py <skeleton> low high k.

## L-lib-6379 (solid prove, 36 pts): low 3846288804 high 2661495227, <= 13 subcubes
- cover.py: 33 ones, 98 inside cubes, 28 maximal; K=13 UNSAT, K=14 SAT. Statement false; released statement_seems_false 00:50Z.

## L-clb-146 (solid refute, 33 pts): no monotone circuit <= 12 gates with wires = 4x4 mask 311 and its complement
- mask 311 rows: 1110 / 1100 / 1000 / 0000 (u+v <= 2). Hand circuits: table 7 gates, complement 8 (nested chains).
- promise_sat MONO=1 JOINT=1 SYM=1 rep 4 4 311 S, S=12 and S=11 started 00:50Z.
- Only merged refute of this family: L_clb_162.lean (273 KB, bespoke proof).

## L-meta-19528 (solid prove, 45 pts): 5x5 mask 3195660, AND/OR/NOT fan-in 2, <= 10 gates
- Table rows: 00110 / 00011 / 00001 / 10000 / 11000.
- gen/vnrange.py (the mirror search, NN=5, any number of NOTs) at K1=10: 36 roots, all refuted, 147065 nodes, ~20 s.
  No circuit of <= 10 gates. (promise_sat S=10 cadical/glucose unfinished after 1.5 min.) Released statement_seems_false 00:57Z.
- L-lib-7079 (low 3843521523 high 1400677084, <= 13): cover.py K=13 UNSAT; released statement_seems_false 00:58Z.
- L-lib-7223 (low 284338923 high 2053750774, <= 15): K=15 UNSAT, K=16 SAT; released statement_seems_false 00:58Z.

## L-meta-2082 (hard refute, 111 pts): PG(2,3) 'no 64-gate AND/OR circuit with a double re-read incidence'
- A lower bound over all 64-gate circuits on 26 inputs (PG(2,3) family, research per NOTES). Released missing_lemma 00:58Z.
- L-lib-7053 (low 926798995 high 2758500580, <= 15): K=15 UNSAT; released statement_seems_false 00:59Z.
- L-meta-124347: monotone K1=13 mirror search unfinished after 15 min (K1=12 alone was 89052 nodes; growth ~200x per level,
  value presumably >= 14). A kernel certificate in the V_meta first-template format is far over the check limit. Released out_of_time 00:59Z.

## L-meta-124427 (hard value, 122 pts): monotone 6x6 table 13225311421, value_max 21
- rows 101111 / 010011 / 110001 / 010010 / 001010 / 001100.
- Mirror search NT=0 (gen/vnrange.py): K1=11: 534 nodes refuted; K1=12: 47856 nodes refuted (~90x per level).
  Released out_of_time 00:59Z (same reason as 124347).
- L-clb-146: promise_sat S=12 and S=11 (JOINT) both unfinished after 21 min. Released missing_lemma 01:11Z (a lower bound; no generator).

## L-meta-124144 (hard value): monotone 6x6 table 2633643143, value_max 20
- Mirror NT=0: K1=11 446 nodes, K1=12 79885 nodes, both refuted (value >= 13, tree grows ~180x per level). Released out_of_time 01:12Z.
- L-lib-6705 (low 2437780107 high 2108459375, <= 15): K=15 UNSAT; released statement_seems_false 01:12Z.

## L-meta-124607 (hard value): one-NOT 6x6 table 281618028 (rows 001101/100110/010010/010011/000010/000000), value_max 14
- Mirror (gen/vnrange.py, NN=6, any NOTs): K1=10: 1 root, 529 nodes, refuted. K1=11: 38 roots, 99063 nodes (root 36: 95934), all refuted
  => no circuit <= 11. K1=12: 49 roots; 47 refuted (root 48 alone 828295 nodes), roots 42 and 46 still running at 01:16Z.

## L-meta-124991 (hard value): one-NOT 6x6 table 11172692135 (rows 111001/010000/001110/001111/100110/010100), value_max 16
- Mirror: K1=10: 0 roots (refuted trivially). K1=11: 37 roots, 1479 nodes, all refuted. K1=12: 49 roots, 521441 nodes, all refuted.
  => value >= 13; a kernel proof at K1=12 replays ~521k nodes (about 30-50 min): over the check limit. Released out_of_time 01:16Z.
- Planner test: gen/v6plan.py (budget 1500 nodes per decl, expand_refute splits) on the sibling table: file builds, 6:00 wall
  under heavy CPU load, RSS 5.25 GB.

## L-meta-125023 (hard value): one-NOT 6x6 table 17816494766, value_max 16
- Mirror (gen/screen.sh): K1=10: 0 roots. K1=11: 37 roots, 1265 nodes, refuted. K1=12: 49 roots, 486266 nodes, all refuted => value >= 13.
  Kernel replay of ~486k nodes is far over the limit. Released out_of_time 01:34Z.
- Merged V_meta_124601__k10 uses the same template with only P = 31 chosen pairs (rows2P is a short list) and splits ROOTS by
  high-pin suffixes. gen/cegar.py (pair-subset CEGAR) from 6 random pairs: no iteration finished in 6 min (killed).
- Kernel timing, gen/t607.lean (K1=11 refutation for 124607, 99063 nodes, 95 decls, budget 3000): still building after 11 min.
- L-meta-124607: roots 42 and 46 at K1=12 unfinished after 37 min (killed). Even at value 12 the K1=11 file (99k nodes) did not build in 14 min. Released out_of_time 01:36Z.

## L-meta-9248 (open prove, 831 pts): no RUP run (clause learning by unit propagation) of length <= 12 refutes PHP(5,4)
- Merged positive rows: L_meta_115672 (<= 15, 6.9 KB, clauses + UP trails checked by decide), L_meta_9250 (<= 24), 9466 (<= 53).
  The desk's own run reached 13. A 12-clause run would make this row false (and its positive twin provable in the 115672 format).
- L-meta-9248/rupsat.py L R: SAT encoding (L learned clauses, last empty; UP closure unrolled R rounds). Runs started 01:35Z:
  (12,6) 647k vars 2.56M clauses; (13,6) 764k vars 3.02M clauses; 01:37Z (12,10).
- gen/t607.lean finished: 15:19 wall, max RSS 11.26 GB (99063 nodes, budget 3000 nodes per decl). Chunking does not bound memory:
  RSS grows with the total number of nodes in the file (merged sibling: ~6k nodes, 4.4 GB). Feasible files need well under ~20k nodes.
  (It also exposed a v6file.py replacement-order bug for k=12, fixed: tools/v6/v6file.py.)
- Encoding check on smaller PHP (rupsat_t.py, NP/NH env): PHP(3,2): L=1 UNSAT, L=2 SAT. PHP(4,3), R=6: L=3 UNSAT, L=5 SAT
  (run: x00 v -x12 / x20 v x30 v -x21 / x00 v -x10 / x00 / empty); L=4 with R=8: UNSAT (about 10 min). So T(2)=2, T(3)=5, desk T(4)<=13.
- PHP(5,4) L=12: unconstrained R=6, R=10, width<=4 R=8, and with C10 fixed to the unit x00 / -x00 (W=4, R=8): all unfinished
  after 15-25 min (killed 02:00Z). The 2, 5, 13 pattern suggests 12 is impossible (this row true), which needs an exhaustive
  certificate. Released missing_lemma 02:00Z.
- The RUP emitter (tools/rup_emit.py + tools/rup_tmpl_115672.lean) rebuilt the merged 15-clause run in 7 s.

## L-meta-124624 (hard value, 101 pts): one-NOT 6x6 table 1232380697, value_max 16
- rows 100110 / 001100 / 010100 / 101110 / 100100 / 100000.
- Mirror: K1=9: 0 roots. K1=10: 1 root, 145 nodes. K1=11: 38 roots, 30910 nodes, all refuted => value >= 12.
- K1=12 (3 processes): 34 of 49 roots refuted (587693 nodes) by 02:00Z, none live.
- Test build of the K1=11 lower-bound file (plan budget 1500, 48 decls, dummy witness) started 01:56Z: gen/t624.lean.
- K1=12 at 02:05Z: 40 of 49 roots refuted, 5,453,527 nodes, none live (killed).
- gen/t624.lean (K1=11, 30910 nodes, 48 decls): 7:08 wall, max RSS 8.78 GB: over the ~6.5 GB limit even if the value were 12.
  Memory model from 3 builds: ~4.4 GB at 6k nodes, 8.8 GB at 31k, 11.3 GB at 99k (decls are checked in parallel, so chunking
  does not help). Released out_of_time 02:06Z.
- L-lib-6627 (low 2681727384 high 3173577427, <= 16): K=16 UNSAT; released statement_seems_false 02:06Z.

## L-meta-2029 (hard refute, 205 pts): negation of "edge functions of girth>=5 graphs need monotone size linear in |E|"
- Needs, for every c, a girth-5 graph whose edge function has monotone circuits smaller than |E|/c: research. Released missing_lemma 02:07Z.

## L-meta-18948 (solid prove, 59 pts): PG(2,3) monotone circuits true on incidences, false on maximal non-incident pairs need >= 63 gates
- A lower bound over all monotone circuits (PG(2,3) family, research). Released missing_lemma 02:07Z.

## L-meta-42697 (solid refute, 52 pts): vertex cover + two parity outputs need > 15 gates (mask 258987200)
- Lower bound twin of L-meta-42696 (run 13: hand circuit 16, 15 not found by SAT in 40 min); merged refutes of this family are ~250 KB certificates. Released missing_lemma 02:08Z.

## L-meta-124782 (hard value, 131 pts): one-NOT 6x6 table 5551942363, value_max 20
- Mirror: K1=11: 44 roots, 16349 nodes, refuted (value >= 12). K1=12: 56 roots, 3735941 nodes, all refuted => value >= 13. Released out_of_time 02:20Z.

## L-meta-124750 (hard value, 123 pts): one-NOT 6x6 table 4441784148, value_max 17
- Mirror: K1=10: 0 roots. K1=11: 37 roots, 2847 nodes, refuted. K1=12: 49 roots, 998415 nodes, all refuted => value >= 13. Released out_of_time 02:24Z.

## Run summary
- 0 results. 23 units taken 00:04Z-02:24Z, all released (see the sections above). No unit held at the end; no carryover.

## L-meta-124692 (hard value, 127 pts): one-NOT 6x6 table 2009737202, value_max 20
- Mirror: K1=10: 6 roots, 236 nodes, refuted. K1=11: 44 roots, 97259 nodes, refuted => value >= 12; any lower-bound file needs >= 97k nodes (~11 GB). Released out_of_time 02:25Z.

## L-meta-124738 (hard value, 131 pts): one-NOT 6x6 table 4006711319, value_max 18
- Mirror: K1=10: 1 root, 199 nodes. K1=11: 38 roots, 10694 nodes, refuted. K1=12: 49 roots, 1497087 nodes, all refuted => value >= 13. Released out_of_time 02:29Z.
- Run total: 25 units, 0 results; nothing held at the pause.

## L-meta-124973 (hard value, 141 pts): one-NOT 6x6 table 19953681153, value_max 15
- Mirror: K1=10: 0 roots. K1=11: 37 roots, 2219 nodes, refuted. K1=12: 49 roots, 978155 nodes, all refuted => value >= 13. Released out_of_time 02:33Z.
- Run total: 26 units, 0 results; nothing held at the pause.
