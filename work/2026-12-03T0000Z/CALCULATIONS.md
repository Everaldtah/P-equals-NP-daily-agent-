# Calculations, run 2026-12-03T0000Z

## L-meta-127662 (hard value, 197 pts)
Statement: least k with HasCircuitSize 6 f k ∧ ∀ t, HasCircuitSize 6 f t → k ≤ t, f = testBit 9837269189620217653 (tableIndex x); AND/OR/NOT fan-in 2, NOT counted. Desk upper bound 14.
- `python3 tools/ge/auto.py 127662 9837269189620217653 .` (work/.../127662/auto.log): certifiable gate-elimination bound 10 (4-input leaves capped 7); exact-leaf bound 11 > 10: not certifiable with capped leaves.
- Refreshed tools/ge/leafdb.json from the fork (4553 merged lower-bound theorems; 4-input with K=8: 5 tables).
- `python3 tools/ge/gedb.py T` (new: leaves may be merged theorems up to input permutation): bound 10 (tree: two-step on x1 -> 5-input 17694205 (8), 2835419409 (8)).
- `CAP4=8`: 10. `CAP4=9`: 11 via x3=0 -> 5-input 2234856757 (>= 10) -> x3=1 -> 4-input 34101 whose exact size is 9 (`exact(4,34101)`=9; pure gate elimination to 3-input leaves gives 7).
  So a certificate of value 11 needs a checked 4-input lower bound of 9 (no generator; LRAT at cap 8 is already too big).
- `autox.py T` = synth.py 6 T 11 with FAN1 3:or,4:and,5:and: running (started 00:08Z).
- autox.py at 11: UNSAT (finished 00:15Z, ~7 min). Value >= 12. Exact-leaf bound only 11: not certifiable.

## New tool tools/ge/pbgen.py (PB leaf generator, reproduces merged V_meta_125689__k10 PB.prove_base)
- `python3 tools/ge/pbgen.py 4 53711 8 pb/PBTest.lean`: levels 6/5/4 = 27/305/201 states, HB tables identical to the merged
  file; 91 KB; `lake env lean pb/PBTest.lean` passes in 42 s (0 errors).
- Leaves: 24744 val 8: 26/283/210/24/1 states, 93 KB; 29949 val 8: 26/275/172/18/2, 91 KB; 34101 val 8 ok;
  34101 val 9: 27/599/2439/953/12/1 states, 208 KB. 24744 / 29949 at val 9: "a run reaches the goal" (exact 8, consistent).

## L-meta-127457 (hard value, 164 pts), table 8412830485922752512, desk upper bound 14
- gedb.py: bound 10 (cap 7). CAP4=9: 11 via x3=1 -> 5-input 1952513448 (>=10, two on x3 -> 4-input 24744 (8), 29949 (8)).
- autox.py at 11 (FAN1 3:and): running from 00:19Z.

## L-meta-124957 (hard value, one-NOT 6x6 table 18609705132, value_max 15)
- tools/v6/fullscreen.sh: K1=9: 0 roots; K1=10: 6 roots 59 nodes; K1=11: 44 roots 22423 nodes, no FOUND (value >= 12); K1=12 running.
- K1=12 (4 lanes, 900 s each): 55 roots finished, 4,845,452 nodes, no FOUND. Released out_of_time.

## L-meta-1905 (hard refute): no calculation beyond reading the definitions; released missing_lemma (see log).
## L-meta-124878: same table as run 2026-12-02 (value >= 13); released out_of_time at once.

## L-meta-127300 (hard value, 223 pts), table 18392193170969391870, desk upper bound 14
- CAP4=9 gedb.py: bound 12: two on x0 -> 5-input 4131806926 and 4149698527 (both >= 10 by one on x0=1 -> 4-input 53563, exact 9).
- autox.py (synth.py 6 T 12, FAN1 none): started 00:29Z.

## L-meta-125246 (hard value, any-NOT 6x6 table 440455019): fullscreen.sh K1=9: 0; K1=10: 7 roots 454 nodes;
K1=11: 45 roots 94873 nodes, no FOUND. Over the kernel budget; K1=12 stopped. Released out_of_time.

## gefile.py + PB leaves (GE_PB=1), end-to-end test
- Test function: 5-input T=3520004096 = x4 AND g(x0..x3), g = 53711. `synth.py 4 53711 8` SAT in seconds:
  "or 2 3;not 3;or 1 5;or 0 6;and 1 2;and 4 7;not 9;or 8 10"; 5-input witness = that + "and 4 12" (9 gates).
- `GE_PB=1 gefile.py 99999 5 3520004096 9 ... pb/V_meta_99999__k9.lean 4`: 137 KB, 2 nodes; `lake env lean`: 0 errors, 1m14s.
- PB_34101_9.lean (value-9 leaf, 208 KB): 0 errors, 6m24s (machine loaded with 5 other processes).

## L-meta-124970 (hard value, one-NOT 6x6 table 19526889332)
- vscreen.sh: K1=9 0 roots, K1=10 0 roots, K1=11 37 roots 1098 nodes, no FOUND.
- `NN=6 NT=1 vnrange.py 19526889332 12 st 4` st=0..3: 49 roots, 373480 nodes, no FOUND (about 2 min): value >= 13. Released.

## L-meta-125039 (one-NOT 6x6 table 15088035712): vscreen.sh K1=9 1 root 63 nodes; K1=10 3 roots 6101; K1=11 39 roots 706925 nodes, no FOUND. Released.

## L-meta-125284 (any-NOT 6x6 table 3469223224): vscreen K1=9 0, K1=10 0, K1=11 37 roots 1693 nodes; K1=12 (vnrange 4 lanes) 49 roots 628892 nodes, no FOUND: value >= 13. Released.

## L-meta-125379 (any-NOT 6x6 table 9580529057): vscreen K1=9 0, K1=10 0, K1=11 37 roots 1417 nodes; K1=12 49 roots 509348 nodes, no FOUND: value >= 13. Released.

## L-meta-125476 (any-NOT 6x6 table 17753865830): vscreen K1=9 0, K1=10 0, K1=11 37 roots 1710 nodes; K1=12 49 roots 675369 nodes, no FOUND: value >= 13. Released.

## L-meta-127826 (hard value, 140 pts), table 1528258993311474272, desk upper bound 14
- CAP4=9 gedb.py: bound 11: two on x2 -> 5-input 1433751584 (>= 9: one x1=0 -> 4-input 23880, exact 8) and 326570598 (>= 9: one x2=1 -> 4-input 5910, exact 8).
- KISSAT autox.py (synth at 11): started 00:51Z.

## Circuit-finding runs (00:41Z-)
- Built kissat (/tmp/kissat); synth.py env KISSAT runs it on the DIMACS. Test: synth.py 4 53711 8 SAT, 7 UNSAT (seconds).
- cadical synth runs stopped without result: 127457 S=11 (00:19-00:53Z, 34 min), 127300 S=12 (00:29-00:53Z, 24 min).
- kissat runs restarted 00:54Z (127457 S=11 FAN1 3:and; 127300 S=12), 127826 S=11 kissat from 00:51Z.
- New tools/ge/cgp.py (1+4 CGP): finds 53711 in 8 gates in 3 s, the 5-input test in 9 gates in 10 s.
  Running from 00:54Z: 127300 S=12 seed 11, 127457 S=11 seed 12, 127826 S=11 seed 13 (3000 s each).
- cgp.py rewritten (redundant genome 3S, fitness (errors, active gates)): finds the merged 10-gate circuit of 17433716740393598975 in 16 s CPU. Old CGP runs (no result) replaced at 01:01Z by the new one (seeds 21/22/23).

## L-meta-127462 (hard value, 166 pts), table 9872885456419391626, desk upper bound 14
- CAP4=9 gedb.py: bound 10: one x2=0 -> 5-input 2475925386 (>= 9: one x3=0 -> 4-input 37770, exact 8).
- KISSAT autox.py: synth at 10 with FAN1 2:or,4:or, started 01:09Z.
- synth at 10 (kissat, FAN1 2:or,4:or): UNSAT at 01:13Z (4 min). Value >= 11 > certifiable 10 (= exact-leaf bound).
- PB on 5-input leaves: `pbgen.py 5 2475925386 9`: levels 38/532/380/14/1 states (0.3 s); val 10: 38/1187/5847/2977/168/8/2
  states, 416 KB file (3.6 s); val 11: "a run reaches the goal" (34 s) -> exact size of 2475925386 is 10 (certifiable).
  So 127462 is certifiable at 11 = 1 + 10 if an 11-gate circuit exists. FAN1 2:or sound at S=11 (restriction x2=0 needs 10).
- 01:17Z: kissat synth S=11 FAN1 2:or and cgp.py S=11 seed 31 started.

## PB on 5-input restrictions (01:17Z)
- 1952513448 (127457): val 10 ok (308 KB, 4 s), val 11 ok (2.5 MB, 30 s) -> needs >= 11, so 127457 value >= 12. Released.
- 1433751584 and 326570598 (127826): val 10 "a run reaches the goal" -> exact 9; bound of 127826 stays 11.
- 4131806926 (127300): val 10 ok (373 KB, 3 s); val 11 running.
- 4131806926 (127300) val 11 ok (3.2 MB, 38 s); 4149698527 (127300) val 10 ok (806 KB), val 11 "a run reaches the goal"
  (exact 10). So 127300's bound stays 2 + min(11, 10) = 12; a 12-gate circuit would make the value 12.
- pbgen.py: PB_CHECK=1 skips the hash-collision error (check-only), PB_CHUNK (default now 48) = states per decide theorem.

## FAN1 from PB-exact restrictions (01:29Z, work/.../fanchk.py T V: PB search of each 5-input restriction at V)
- 127826 (V=10): only x3=0 (896868448) needs >= 10 (val 11: a run reaches the goal -> exact 10); others less or inessential.
  -> FAN1 3:or sound at S=11. kissat S=11 FAN1 3:or started 01:32Z (the run without FAN1, 00:51-01:32Z, stopped).
- 127462 (V=10): x1=0 (320020226) and x2=0 (2475925386) need >= 10 -> FAN1 1:or,2:or at S=11; kissat restarted 01:32Z.
- 127300: x0=1 (4131806926) needs 11 = S-1 -> FAN1 0:and at S=12; kissat started 01:28Z (the run without FAN1 stopped 01:32Z).
- 01:43Z: cgp2 runs for 127300 (S=12) and 127826 (S=11) stopped after ~23 min CPU each, no circuit (load 9 on 4 cores).
- PB5_2475925386_10.lean (5-input val 10, 308 KB, chunk 48) build 1: 29 min wall (load 9, ~17+ min CPU), FAILED:
  "maximum recursion depth has been reached" on the long HTl/PTl list literals (level 6: 92 blocks), then noncomputable
  follow-ups. Fix: `set_option maxRecDepth 100000 in` before each HTl/PTl def (pbgen.py). Rebuild started 01:54Z.
- 127462: kissat S=11 FAN1 1:or,2:or UNSAT at 01:54Z (22 min) -> value >= 12. Released missing_lemma.

## L-meta-125006 (one-NOT 6x6 table 13667211733): vscreen K1=9 0, K1=10 0, K1=11 37 roots 1071 nodes, no FOUND. Released.

## L-meta-125432 (any-NOT 6x6 table 14348256266): vscreen K1=9 0, K1=10 7 roots 656 nodes, K1=11 45 roots 91880 nodes, no FOUND. Released.

## L-meta-19222 (solid prove, 55 pts): RepSizeAtMost (four disjoint 4x4 crowns, 16x16) 42; desk circuit 43
- Masks (bit 16u+v style m*u+v): one crown 4x4 = 31710; two crowns 8x8 = 8120219788758420750.
- Hand construction: TH2(u_0..u_3) per block with u_i = r_i | c_i: 11 gates per crown, 47 total (worse than the desk's 43).
- `MONO=1 SYM=1 promise_sat.py rep 4 4 31710 9`: unfinished in 100 s (load 7+). `... rep 8 8 8120219788758420750 20`
  (3380 vars, 2.65M clauses): started 02:02Z.
- PB5_2475925386_10.lean rebuild with maxRecDepth fix: 0 errors, real 18m06s (load ~6 on 4 cores); see user time in pb/build5_10b.log.
- 19222: two-crown SAT at 20 unfinished after 14 min; released out_of_time 02:16Z.

## L-meta-19703 (solid prove): 5x5 mask 7865809, AND/OR/NOT <= 10
- `MONO=0 SYM=1 SOLVER=cadical153|glucose4 promise_sat.py rep 5 5 7865809 10` (860 vars, 154k clauses): unfinished 02:16-02:30Z.

## End of run (02:30Z)
- kissat S=12 FAN1 0:and for 127300 (01:28-02:30Z, 62 min): unfinished. kissat S=11 FAN1 3:or for 127826 (01:32-02:30Z): unfinished;
  127826 was proved by another agent meanwhile (beat STOP).
- Results this run: 0. Released: 127662, 1905, 124878 (x2), 124957, 125246, 124970, 125039, 125284, 125379, 125476, 127457,
  127462, 125006, 125432, 125350, 19222, 19703, 127300; 127826 stopped by the desk.
