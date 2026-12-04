# Calculations, run 2026-12-04T0000Z

## Setup (00:02-00:11Z)
- clone --depth 50 fork, gh repo sync, reset to origin/main (aebf800f1), pnp.sh setup + lake build PEqualNP.Defs: OK.
- kissat built in /tmp/kissat (1 min).

## L-meta-125445 (carryover; hard value, any-NOT 6x6, T=15462172515, 14400 pts), taken back 00:05Z
- Table (row i: cols j with f=1): r0 {0,1,5}; r1 {0,2,3,4}; r2 {5}; r3 {0,1,2,5}; r4 {0,3,4}; r5 {1,2,3}.
- 13 certifiable from the previous run (work/2026-12-03T1600Z/125445/plans12.json). Need a 13-gate circuit.
- harvest.py: 1226 6x6 circuits in merged files; the 141 merged 13-gate (k13) circuits use 0 NOT (29), 1 NOT (107), 2 NOT (5).
- NEW tools/v6b/rep_sat2.py = rep_sat.py + all gate functions distinct / non-constant / not an input, no NOT of NOT.
  Sanity: table 1820 S=3 UNSAT, S=4 SAT (verified).
- 00:11Z started (kissat, timeout 7000 s): a: MAXNOT=2 OUTOP=0(and) S=13; b: MAXNOT=2 OUTOP=1(or) S=13;
  c: complement table 53257304220 S=12 MAXNOT=1 (= NOT output, 13 gates with <= 2 NOTs).
- 00:15Z d: MAXNOT=1 NOTOUT=1 S=13 SEED=4.
- 00:13:46Z beat: "no such live lease" (lease issued 2026-12-03T22:01Z, live false); next --unit says "held" by another.
  Dropped; the four searches a-d killed at 00:15Z (unfinished, ~6 min each).

## L-meta-125394 (carryover; hard value, any-NOT 6x6, T=11026188092, 14400 pts), taken back 00:15:47Z
- Table: r0 {2,3,4,5}; r1 {2,3,4}; r2 {2,5}; r3 {0,2,3}; r4 {0,4}; r5 {1,3}. 13 certifiable (work/2026-12-03T1600Z/125394/plans12.json).
- 00:16Z started a-d as for 125445 (rep_sat2 kissat, timeout 7000 s): a MAXNOT=2 OUTOP=0 S=13; b MAXNOT=2 OUTOP=1 S=13;
  c complement 57693288643 S=12 MAXNOT=1; d MAXNOT=1 NOTOUT=1 S=13.
- harvest prior (141 merged 13-gate 6x6 circuits): op counts (AND,OR,NOT) = (3,9,1) 76, (3,10,0) 23, (2,10,1) 20,
  (4,8,1) 11, (2,11,0) 5, (2,9,2) 3, (3,8,2) 2; output op OR 117, AND 20, NOT 4; a NOT reads an input in 5 of 141.
- rep_sat2.py new env COUNTS=a,o,n (exact op counts), NOTINP=0. Sanity 1820 S=4: COUNTS=1,2,1 UNSAT, COUNTS=1,3,0 SAT.
- 00:18Z: killed a, c, d (1-2 min, unfinished; outputs deleted). Kept b (MAXNOT=2 OUTOP=1). Started cubes (OUTOP=1 NOTINP=0):
  e391 COUNTS=3,9,1; e2101 COUNTS=2,10,1; e481 COUNTS=4,8,1 (timeout 7000 s).
- harvest.py now also reads the `gates := [⟨GateOp.op, [a, b]⟩, ...] output := n` format: 1253 circuits (146 k13).
- permmatch.py 11026188092 (all 1,036,800 row/col permutations x transpose, and complements) vs the 1253 harvested
  tables: no match.
- NEW tools/v6b/mn_sat.py T S K: multi-input AND/OR nodes + NOT nodes (K nodes, cost = sum(items-1) + #NOT <= S).
  Sanity 1820: (S,K)=(4,3) SAT verified; (3,3), (3,2), (4,2) UNSAT.
- 00:19Z benchmark: mn_sat 9938394685 (merged value 13, its circuit has K=11 nodes) S=13 K=11, kissat, nice 5, timeout 900.
- 00:29Z mn_sat benchmark K=11 killed after 10 min (unfinished).
- NEW tools/v6b/mn2_sat.py T S K: nodes = AND(OR-term, OR-term) / NOT(OR-term) / shared OR(term); OR-terms are subsets
  of inputs+earlier nodes (no OR-chain order symmetry). The 146 merged 13-gate circuits have K = 4 (2), 5 (22), 6 (32),
  7 (58), 8 (29), 9 (3) such nodes. Sanity 1820: (S,K)=(4,1) SAT; (3,1),(3,2),(4,2) UNSAT.
- Benchmark 9938394685 (merged value 13) S=13 K=5: SAT in ~9 min wall (~7 min CPU, shared core), verified 13 gates:
  or 5 7;not 12;or 3 6;or 1 9;or 15 11;or 8 14;and 16 17;or 4 18;not 19;or 10 20;or 9 13;or 22 14;and 21 23.
  (rep_sat2 on the same table S=13: no answer in 5 min.)
- 00:39Z 125394: killed rep_sat2 b, e2101, e481 (21 min, unfinished). Kept e391. Started mn2_sat S=13 K=6, 7, 8 (kissat, timeout 7000).
- Pipeline test: gen.py (template V_meta_125233__k13, plans12.json of 125394, a dummy circuit) -> lake env lean: 16 errors
  (2:26 wall): the template's split heavy-root sections hr3/hr6/hr22/hr55 (old table) were left in. FIX in tools/v6b/gen.py:
  cut from the first `def hrN_root` too. Rebuild test started 00:41:35Z (expect only the upper-circuit error).
- Rebuild test: only the expected upperRep error (dummy circuit); 1:39 wall, 4.1 GB RSS: pipeline OK for 125394.
- 00:44Z killed rep_sat2 e391 (26 min, unfinished); started mn2_sat K=5 (ANDSYM=1) S=13.
- 00:59Z killed mn2 K=8 (21 min, unfinished); started mn2 S=14 K=6 (calibration / seed for window search).
- mn2_sat.py: env FIXED="gates" (kept gates become free items). NEW tools/v6b/window.py T S "gates": keep a
  predecessor-closed subset of a known circuit, re-synthesise the rest (mn2 FIXED, K<=4, pysat, TO s each).
  Sanity: 1820 FIXED="or 0 1" S=3 K=1 SAT, S=2 UNSAT; window.py on the 13-gate benchmark circuit at S=13 OK.
- mn2 sanity on merged value-11 table 13161584590: K=3,4 UNSAT, K=5 SAT (11 gates) in seconds (pysat).
- 125394 runs (all kissat, unfinished when killed at 01:20Z): mn2 S=13 K=5 (37 min), K=6/K=7 (42 min), K=8 (21 min);
  S=14 K=6 (13 min); S=15 K=4 UNSAT (2 min), K=5/K=6 (15 min); S=16 K=5/K=6 (8 min). rep_sat2 cubes 20-26 min.
  Even 15/16-gate circuits were not found in minutes here (merged value-11 tables solve in seconds): hard table.
- Released L-meta-125394 out_of_time 01:20Z.

## L-meta-19158 (solid prove, 14400 pts), taken 01:20:28Z
- Statement: ∀ n s A C, 3 ≤ n → FanInTwo C → C.size ≤ s → Represents A C → RepSizeAtMost A (s + (2n-5)).
  (General AND/OR/NOT circuit on the n x n one-a-side promise -> monotone one at most 2n-5 larger.) Truth unknown.
- 19158/gap.py n: exact least sizes (pysat, fan-in-2, no constants) per table class (row/col perm + transpose).
  n=3 (all 36 classes): max(monotone - general) = 1 (tables 27, 78, 94, 118, 238, 239, 255); bound s+1 holds at n=3.
- n=4 (192 classes, cls.py): for each class, general least g, then monotone SAT at g+3 (UNSAT would be a counterexample,
  gap >= 4). 4 workers from 01:22Z.
- 01:40Z: n=4 stopped at 105/192 classes, no counterexample (all within general+3). Released missing_lemma.

## L-meta-125002 (hard value, one-NOT 6x6, T=13007514466, 14400 pts), taken 01:39:35Z
- Table rows: r0 {1,5}; r1 {0,2,3,5}; r2 {1,2,3,5}; r3 {0,1,4}; r4 {0,1,2}; r5 {2,3}.
- From run 2026-12-03T1600Z: plans12.json 0 fails, 3005 nodes (13 certifiable); plans13 0 fails but 333,790 nodes.
- permmatch.py: no merged table equal up to permutation/transpose/complement.
- 01:40Z mn2_sat MAXNOT=1 S=13 K=5,6,7,8 (kissat, timeout 4000 s).
- gen.py test with one-NOT template V_meta_124972__k13 + plans12.json (dummy one-NOT circuit) -> build3.log.
- build3 (one-NOT template, plans12 of 125002, dummy circuit): only the upper-circuit errors (ReadsBack/Represents of the dummy); 1:39 wall. Pipeline OK.
- 01:48Z mn2 MAXNOT=1 S=14 K=6 (seed for window.py).
- 02:13Z mn2 MAXNOT=1 S=13 K=5: UNSAT (33 min). Started K=7 SEED=7 on the freed core.
- Pause 02:30Z: mn2 MAXNOT=1 S=13 K=6, K=7 (50 min), K=8 (50 min), K=7 SEED=7 (17 min), S=14 K=6 (42 min): all
  unfinished, killed. K=5 at S=13: UNSAT (33 min). Released L-meta-125002 out_of_time 02:30Z; in logs/CARRYOVER.md.

## Run summary
- 0 results (RESULTS.md empty). Units: 125445 (lease died, dropped), 125394 (out_of_time), 19158 (missing_lemma),
  125002 (out_of_time, carried over).
