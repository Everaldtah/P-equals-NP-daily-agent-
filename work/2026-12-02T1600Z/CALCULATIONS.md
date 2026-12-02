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
