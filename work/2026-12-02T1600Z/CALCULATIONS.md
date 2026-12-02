# Calculations, run 2026-12-02T1600Z

## Tool test: tools/ge/gefile.py (gate elimination + LRAT leaves, template merged V_meta_100071__k9)
- Test: 4-input table 0xec80, k=5, witness "and 0 2;or 3 4;and 3 4;and 1 5;or 6 7", LEAF=3:
  tree f_0 --(x0:=1)--> 3-input 0xe8 (exact 4, LRAT s=3: 84 steps, 1086 hints). File 54.8 KB.
  `lake env lean` passed in 13 s (only the `__` name-style warning).

## L-meta-127472: six-input table 14723674968864011135 (0xcc55005ff373337f), exact AND/OR/NOT fan-in-2 size; desk 14
- Gate-elimination bound (tools/ge/gelib.py, B = max_i max(1+B(f|x_i=c), 2+min(B(f|0),B(f|1)))):
  3-input exact leaves: 9; 4-input exact leaves: 10 (path x0:=1 -> 5-input 0xa003d557 (9) -> x1:=0 -> 4-input 0x8357, exact 8).
  With 4-input leaves capped at 7 (GE_CAP=4:7): still 10: two-step on x0: 0xaf0fdd5f -(x1:=0)-> 0xb357 (7), 0xa003d557 -(x0:=1)-> 0xc181 (7). Cap 6: 9.
- LRAT sizes (gennot_tt + cadical --lrat, core hints by tools/lrat_core.py): 4-input 0x8357 at s=7: 509k-720k hints over 5 seeds/options (too big for 512 KiB);
  at s=6: 98,888 hints.
- Merged value theorems (tools/ge/vdb.txt, 7820 entries): no input permutation of f or of its 12 restrictions matches.
- Exact size: tt_multi.py 6 T S for S=9..12 (4 processes), S=11,12 killed after ~8 min; tools/ge/synth.py (symmetry broken) S=9,10 started 16:18Z.

## L-meta-125406: 6x6 any-NOT value, table 11848289465 (value_max 16)
- vscreen.sh (NT=1): K1=9 0 nodes, K1=10 0 nodes, K1=11 37 roots / 1,249 nodes, no FOUND.
- vnrange.py 11848289465 12 {0,1} 2 (NN=6 NT=1): 49 roots, 450,893 nodes, no FOUND (about 5 min). Value >= 13. Released out_of_time.

## L-meta-125302: 6x6 any-NOT value, table 4730115335 (value_max 16)
- vscreen.sh (NT=1): K1=9 0, K1=10 0, K1=11 37 roots / 1,362 nodes, no FOUND.
- vnrange.py 4730115335 12 {0,1} 2: 49 roots, 611,405 nodes, no FOUND (6 min). Value >= 13. Released out_of_time.

## L-meta-125148: 6x6 one-NOT value, table 11653274628 (value_max 16)
- vscreen.sh (NT=1): K1=9 0, K1=10 0, K1=11 37 roots / 1,231 nodes, no FOUND.
- vnrange.py 11653274628 12 {0,1} 2: 49 roots, 473,579 nodes, no FOUND (3 min). Value >= 13. Released out_of_time.
## L-meta-20580 (32x32 <= 150), L-meta-59560 (one-NOT 8-vertex refute), L-meta-124219 (monotone 6x6 value): released at once, no calculation.

## L-meta-124964: 6x6 one-NOT value, table 19030517271 (value_max 15)
- vscreen.sh (NT=1): K1=9 0, K1=10 0, K1=11 37 roots / 1,875 nodes, no FOUND.
- vnrange.py 19030517271 12 {0,1} 2: 49 roots, 453,605 nodes, no FOUND (2.5 min). Value >= 13. Released out_of_time.

## L-meta-127837: six-input table 4547858394547550408 (0x3f1d3d1d3fc8f8c8), exact size; desk 14
- gelib bound: exact 4-input leaves 12 (x4:=0 -> 5-input 0x3d1df8c8 (11, two-step on x3) -> leaves 0x1dc8, 0x3df8 exact 9);
  GE_CAP=4:9 12, 4:8 11, 4:7 10. No permutation match in vdb.txt.
- tools/ge/synth.py 6 T 9: UNSAT in 123 s -> value >= 10. S=10 started 16:48Z.
- 127472: synth S=10 (cadical153, glucose4, maplechrono) running since 16:19-16:29Z, no answer yet; mcb killed 16:48Z to free a core.

## L-meta-125459: 6x6 any-NOT value, table 16476907581 (value_max 16)
- vscreen.sh (NT=1): K1=9 0, K1=10 0, K1=11 37 roots / 1,085 nodes, no FOUND.
- vnrange.py 16476907581 12 0 1: 49 roots, 403,832 nodes, no FOUND (5 min). Value >= 13. Released out_of_time.
- B(f|x_i=c) per (i;c=0,1): x0 9,9; x1 5,7; x2 6,9; x3 6,10; x4 11,10; x5 10,8 -> value >= 12. S=10 killed. Released out_of_time.
- 127472 restriction bounds B(f|x_i=c) (c=0,1): x0 8,9; x1 5,9; x2 9,7; x3 7,6; x4 5,9; x5 9,7.
- FAN1="0:and,1:and,4:and,2:or,5:or" python3 tools/ge/synth.py 6 T S: S=9 UNSAT 7 s, S=10 UNSAT 34 s -> value >= 11
  (sound: a restriction needing >= S-1 gates can remove only one gate, so x_i has fanout 1 into a gate kept alive by c).
  Released out_of_time (gefile bound only 10).

## L-meta-124819: 6x6 one-NOT value, table 6900478741 (value_max 21)
- vscreen.sh (NT=1): K1=9 0, K1=10 1 root / 155 nodes, K1=11 38 roots / 11,309 nodes, no FOUND.
- vnrange.py 6900478741 12 {0..3} 4: 49 roots, 1,582,838 nodes, no FOUND (2.5 min). Value >= 13. Released out_of_time.

## L-meta-125351: 6x6 any-NOT value, table 7654356890 (value_max 15)
- vscreen.sh: K1=10 1 root / 136 nodes, K1=11 38 roots / 19,070 nodes, no FOUND.
- vnrange.py 7654356890 12 {0..3} 4: 49 roots, 3426342 nodes, no FOUND (4.5 min). Value >= 13. Released out_of_time.

## L-meta-124793: 6x6 one-NOT value, table 6075089166 (value_max 16)
- vscreen.sh: K1=10 1 root / 350 nodes, K1=11 38 roots / 62,576 nodes, no FOUND.
- vnrange.py 6075089166 12 {0..3} 4: 49 roots, 11116829 nodes, no FOUND (11 min). Value >= 13. Released out_of_time.

## L-meta-125287: 6x6 any-NOT value, table 3552076457 (value_max 15)
- vscreen.sh: K1=11 37 roots / 1,457 nodes, no FOUND. vnrange.py 3552076457 12 {0,1} 2: 49 roots, 557234 nodes, no FOUND. Value >= 13. Released out_of_time.

## L-meta-129842: six-input table 17940368378628201932 (0xf8f8fdfcfbc8ddcc), exact size; desk 12
- B(f|x_i=c) (c=0,1): x0 6,6; x1 8,3; x2 9,5; x3 6,9; x4 5,7; x5 9,7. B(f) = 10 (exact 4-input leaves), 9 (cap 7).
- Leaf 0x8dbd (exact 8) = input permutation (3,1,0,2) of merged V_meta_125689__k10.L0 (4-input table 53711, >= 8).
- synth.py S=9 with FAN1 1:or,2:or,3:and,5:or: UNSAT (11 s). S=10 with FAN1 2:or,3:and,5:or: UNSAT (186 s). Value >= 11.
- Released out_of_time.

## L-meta-125313: 6x6 any-NOT value, table 5087861853 (value_max 16)
- vscreen.sh: K1=11 37 roots / 1,161 nodes. vnrange.py 5087861853 12 {0..3} 4: 49 roots, 528730 nodes, no FOUND. Value >= 13. Released out_of_time.

## L-meta-124827: 6x6 one-NOT value, table 7036029572 (value_max 16)
- vscreen.sh: K1=11 37 roots / 2,108 nodes. vnrange.py 7036029572 12 {0..3} 4: 49 roots, 715584 nodes, no FOUND. Value >= 13. Released out_of_time.

## L-meta-125479: 6x6 any-NOT value, table 18037008739 (value_max 16)
- fullscreen.sh: K1=11 37 roots / 1,401 nodes; K1=12 49 roots / 629,233 nodes, no FOUND (1.5 min). Value >= 13. Released out_of_time.

## L-meta-125350: 6x6 any-NOT value, table 7590416618 (value_max 15)
- fullscreen.sh: K1=11 37 roots / 1,603 nodes; K1=12 49 roots / 629,572 nodes, no FOUND. Value >= 13. Released out_of_time.

## L-meta-124878: 6x6 one-NOT value, table 5087861853: same table as 125313 (no 12-gate circuit with any NOTs). Value >= 13. Released out_of_time.

## L-meta-124997: 6x6 one-NOT value, table 12109555877 (value_max 16)
- fullscreen.sh: K1=11 37 roots / 1,621 nodes; K1=12 49 roots / 566,956 nodes, no FOUND. Value >= 13. Released out_of_time.

## L-meta-124763: 6x6 one-NOT value, table 4969973070 (value_max 17)
- vscreen.sh: K1=10 6 roots / 72 nodes, K1=11 44 roots / 28,214 nodes, no FOUND.
- vnrange.py 4969973070 12 {0..3} 4: killed after 13 min (background limit); 46 roots done, 3,558,199 nodes, no FOUND; roots 18,22,... (lane 2) and the tails of the other lanes not done. Released out_of_time.

## L-meta-123864: 5x5 any-NOT value, table 16030850 (value_max 13)
- NN=5 NT=1 vnrange.py 16030850 K 0 1: K=8 2 roots / 29 nodes, K=9 28 / 2,708, K=10 36 / 346,420, no FOUND. Value >= 11; K=11 run stopped. Released out_of_time.

## L-meta-127819: six-input table 1138301788261714034, exact size (desk 14)
- gelib.py 6 T 4 (exact leaves): 12 (two-step x5). Cap 7: 10. auto.py FAN1 [0:or,0:and,1:and,2:and,3:or,4:or,5:or,5:and] S=10 UNSAT. Value >= 12. Released out_of_time.

## L-meta-127676: six-input table 12397468594547427379, exact size (desk 14)
- gelib bound 10 (exact and cap 7). auto.py FAN1 [0:and,4:and,5:or] S=10 UNSAT (about 70 s). Value >= 11. Released out_of_time.

## L-meta-129902: six-input table 15096277610483662988, exact size (desk 13)
- gelib exact leaves: 11 (one x4:=1); cap 7: 10. Value >= 11. Released out_of_time.

## L-meta-42691: no circuit <= 15 for 8-input vertex cover (mask 200266944) + taps xor(x0,x4), xor(x4,x5) on covers
- 16 edges listed in the log. tt_multi.py 8 E,x0|x4,x4|x5 S (MONO=1 MINMAX=1) for S=12,13,14: unfinished after 6 min (killed). Released missing_lemma.

## L-meta-125400: 6x6 any-NOT value, table 11566281994 (value_max 15)
- vscreen.sh: K1=10 6 roots / 42 nodes, K1=11 44 roots / 15,524 nodes. vnrange.py 11566281994 12: 56 roots, about 3622705 nodes (root 40 alone 626,495), no FOUND. Value >= 13. Released out_of_time.

## L-clb-254: combination proof; imported modules PEqualNP.MetaComplexity.L115547 and PEqualNP.Library.L3476 are not on main (API 404). Released does_not_elaborate.

## L-meta-125323: 6x6 any-NOT value, table 5907931557 (value_max 15)
- vscreen.sh: K1=11 37 roots / 1,773 nodes. vnrange.py 5907931557 12 {0..3} 4: 49 roots, 885,556 nodes, no FOUND. Value >= 13. Released out_of_time.

## Summary of the run
- 0 results. Units taken and released: 127472, 125406, 125302, 20580, 59560, 124219, 125148, 124964, 125459, 127837, 124819,
  125351, 124793, 125287, 129842, 125313, 124827, 125479, 125350, 124878, 124997, 124399, 124763, 123864, 127819, 127676,
  129902, 42691, 125400, L-clb-254, 125323, 124953, 124935.
- New tools: tools/ge/ (gate elimination + LRAT leaves file writer, symmetry-broken synthesis with FAN1 constraints,
  merged-theorem databases), tools/v6/fullscreen.sh.

## L-meta-124953: 6x6 one-NOT value, table 18086292963 (value_max 15)
- vscreen.sh: K1=10 6 roots / 96 nodes, K1=11 44 roots / 34,449 nodes. vnrange.py 18086292963 12 {0..3} 4: stopped at 18:25Z after 12 roots, 2,483,632 nodes, no FOUND. Released out_of_time.

## L-meta-124935: 6x6 one-NOT value, table 16380445745 (value_max 16)
- vscreen.sh: K1=10 6 roots / 67 nodes, K1=11 44 roots / 28,737 nodes. vnrange.py 16380445745 12 {0..3} 4 (timeout 420 s): 46 roots, 2,559,215 nodes, no FOUND. Released out_of_time at 18:33Z (pause).
