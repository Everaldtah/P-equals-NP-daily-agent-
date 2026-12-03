# Calculations, run 2026-12-03T1600Z

## L-meta-127261 (hard value, 3317 pts)
Statement: least k with HasCircuitSize 6 f k and minimality, f = table 8824856729481650176 (AND/OR/NOT fan-in 2,
all gates counted). Desk value_max 14 (hub circuit with 2 NOTs).
Restrictions (row = 32 bits, x_i=c): see 127261/ (inputs 2|x0... ; x2=0 and x4=1 make some input inessential).
- `CAP4=9 python3 tools/ge/gedb.py T` (40 s): certifiable bound b=11: ('two',5) -> x5=0: 5-input 2054692864 b=9 ('one',0,1) ->
  4-input 30272 leaf 8; x5=1: 2054697072 b=9 ('one',1,1) -> 4-input 26116 leaf 8.
- `PB_CHECK=1 python3 tools/ge/fanchk.py T 10` (1.5 min): restrictions x3=1 (2049997344) and x5=1 (2054697072) NEED >= 10;
  all others less. So value >= 11 and FAN1 "3:and,5:and" is sound at S=11.
- `KISSAT=/tmp/kissat/build/kissat FAN1="3:and,5:and" synth.py 6 T 11` started 16:10Z; `cgp.py 6 T 11 1800 2` started 16:08Z;
  `synth.py 5 2054697072 10` (restriction x5=1: does it have 10 gates?) started 16:10Z.

## L-meta-17625 (hard prove, C4-free TopForm junk-AND step): released missing_lemma at once (research family, NOTES run 10).

## L-meta-42691 (solid refute 1162 pts): no circuit <= 15 for VC of graph 200266944 + parities x0^x4, x4^x5.
Graph edges (16): 04 14 05 25 45 06 16 26 36 46 07 17 27 37 47 67.
- `vcpar_sat.py 200266944 0 4 5 15` started 16:13Z (is the positive twin true?).
- L-meta-127261 result: `synth.py 5 2054697072 10` (x5=1 restriction, kissat, 14 min): UNSAT -> restriction needs >= 11,
  so value >= 12 (> certifiable 11). synth 6 T 11 (FAN1) and cgp 11 unfinished after 14-16 min (killed).
  Structure seen: f|x4=1 does not depend on x5; f|x4=1 = x2 ? NAND(x0,x1) : x0(x1|x3); f|x4=0,x5=0 = x0 ~x1 x2 x3;
  f|x4=0,x5=1 = x2 & ~(x1 & (x0|x3)). Released too_hard 16:24Z.

## L-meta-124765 (6x6 one-NOT value, table 5013543441, value_max 17, 2618 pts)
- `tools/v6/screen12.sh 5013543441 DIR 1 2` (3 min): K1=9,10: 0 roots; K1=11: 37 roots 1815 nodes; K1=12: 49 roots 688470 nodes,
  no FOUND -> value >= 13 (K1=12 tree far over the kernel budget). Released too_hard 16:28Z.

## L-meta-124838 (6x6 one-NOT value, table 7430355792)
- screen12.sh (2 min): K1=11: 37 roots 1147 nodes; K1=12: 49 roots 417106 nodes, no FOUND -> value >= 13. Released too_hard 16:29Z.
- L-meta-42691: vcpar_sat 15 (cadical) unfinished after 22 min (16:13-16:35Z). By hand: cover = x6x7*C' | (x6|x7)*A with
  C' = x4x5 | x0x2x4 | x0x1x5, A = x0x1x2x3x4; on covers x0^x4 = NAND(x0,x4), x4^x5 = NAND(x4,x5); also both parities
  = M&x5, M&x0 with M = NOT(x0x4x5). Hand circuit 16 gates. Lower bound needs a certificate: released missing_lemma.

## NEW: tools/v6b = generator for the "bose317" 6x6 value engine (merged V_meta_124972__k13, 46 merged files)
- That engine refutes level K = value-1 per root (subset of the 12 input signatures) by a projection plan (kill a set of
  inputs = restrict to points where they are 0, + a p/q coordinate pair) and a tiny exhaustive search (excludes/nopt).
- tools/v6b/mirror.py: exact Python mirror (nopt, viable, excludes, project, checkPlan, okRoot).
  Validation: `python3 v6b_test.py V_meta_124972__k13.lean`: all 49 merged roots/plans pass, 4474 nodes total.
- tools/v6b/plans.py T K: all (true,false) pairs (P = t*(36-t)), finds a plan per root (kill masks, most kills first).
  124972 (T=19656571034, K=12): 49 roots, 0 fails, 16736 nodes (P=320).
- 125002 (T=13007514466, K=12): 49 roots, 0 fails, 3005 nodes -> value 13 certifiable if a 13-gate one-NOT circuit exists.
- tools/v6b/gen.py TEMPLATE PLANS NUM k "gates" OUT: writes the file. Test: 124972 regenerated with P=320 plans as
  V_meta_99124972__k13 (125.5 KB), `lake env lean` started 16:35Z.
- 125002 circuit search: `MONO=0 MAXNOT=1 SYM=1 promise_sat.py rep 6 6 13007514466 13` (cadical, glucose4, OUTOP=0) from 16:33Z.
- test build V_meta_99124972__k13 (regenerated 124972, P=320): PASS, 8m17s wall, 6m29s CPU (loaded machine).

## L-meta-125002 (6x6 one-NOT value, T=13007514466, value_max 17)
- screen12.sh: K1=11 37 roots 1545 nodes; K1=12 49 roots 472413 nodes, no FOUND (old engine: value >= 13).
- plans.py T 12: 0 fails, 3005 nodes (lower bound 13 certifiable). plans.py T 13: killed (root 4095 slow, others 4.5-6.3k nodes).
- SAT 13 (MAXNOT=1): cadical + OUTOP=0 cadical from 16:33Z, glucose 16:33-16:56Z (killed), kissat (new KISSAT env) from 16:56Z.
- tools/v6b/cgp_rep.py (CGP on 36-point signatures): too weak (could not find 15 for 125258 in 90 s). Not useful.

## L-meta-125258 (6x6 any-NOT value, T=1547314153, value_max 16)
- screen12.sh: K1=11 37 roots 1369 nodes; K1=12 49 roots 495750 nodes, no FOUND.
- plans.py T 12: 0 fails, 3036 nodes. plans.py T 13: 0 fails, 279747 nodes (likely too slow for the kernel).
- SAT 13 any-NOT: cadical from 16:37Z, kissat from 16:56Z. kissat S=16 test: unfinished in 110 s.

## L-meta-133832 (solid value 84 pts): six-input T=15626911199923260416, value_max 13
- f: x5x4=00: x1x3; 01: 1; 10: x2; 11: (x3 & ~x2) ? x0x1 : (x1 | ~x0).
- gedb CAP4=9: bound 10 ('one',0,1) -> 5-input 2865561504 b=9 -> 4-input 44282 leaf 8.
- fanchk 9: x0=1, x1=0, x2=0, x3=1 restrictions need >= 9. synth 6 T 10 FAN1="0:and,1:or,2:or,3:and" (kissat): UNSAT in 1 min.
- fanchk 10: x0=1 restriction 2865561504 NEEDS >= 10 -> value >= 11, and 11 certifiable via 'one' on x0 + PB 5-input leaf 10.
- synth 6 T 11 FAN1="0:and" (kissat) + cgp 11 started 17:02Z.

## L-meta-125445 (6x6 any-NOT value, T=15462172515, value_max 16, 11715 pts)
- plans.py T 12: 0 fails, 3079 nodes (13 certifiable).
- SAT 13 any-NOT kissat (plain, and OUTOP=1) from 17:20Z.
- killed 125002 cadical runs (39-47 min, no answer) to give 125445 CPU; 125002 kissat continues.
- tools/v6b/rep_sat.py T S: compact encoding (per-gate operand values a_p, b_p; 35k clauses at S=13 vs 457k in
  promise_sat). Checked: {r0,r1}x{c2,c3,c4}: S=3 UNSAT, S=4 SAT (or 0 1;or 8 10;or 9 13;and 12 14). For 125445 even S=16 and
  S=18 did not finish in 100 s (loaded machine): exact synthesis at 13+ gates on 12 inputs is slow.
- 17:30Z: killed 125002 kissat (pair encoding, 33 min). Started rep_sat 125445 S=13 SEED=1 kissat.
- L-meta-133832: synth 5 2865561504 10 (x0=1 restriction): SAT "and 1 4;not 3;not 4;or 0 7;and 2 7;and 0 9;or 3 10;and 5 6;and 8 11;or 12 13"
  -> restriction exactly 10, value in {11,12,13}. synth 6 T 11 FAN1="0:and" (kissat) unfinished at its 40 min timeout;
  cgp 11 (20 min) nothing. Released too_hard 17:53Z.
- L-meta-125002 released out_of_time 18:03Z (13 certifiable via v6b plans; no 13-gate one-NOT circuit found in ~60 min of SAT).
- 125258: promise_sat kissat S=13 any-NOT ended at its 4000 s timeout (18:03Z) unfinished; rep_sat S=13 SEED=3 started 18:05Z.

## Pause 18:21Z
- 125445: promise_sat any-NOT kissat S=13 (17:20-18:21Z, 61 min), rep_sat S=13 SEED=1 (17:30-18:21Z, 51 min), rep_sat
  OUTOP=0 SEED=2 (17:53-18:21Z), topo_sat 114 shapes plain: NOTFOUND (1 min); FREE=3 (17:41-18:21Z) and HS=12 FREE=1
  (NOTFOUND, 54 shapes) / HS=12 FREE=2 (17:44-18:21Z): unfinished. All killed at the pause; no 13-gate circuit.
- 125258: topo_sat plain NOTFOUND (114 shapes); rep_sat S=13 SEED=3 18:05-18:21Z unfinished.
- 125002: topo_sat MAXNOT=1 NOTFOUND (109 shapes).
- Released L-meta-125445 and L-meta-125258 out_of_time 18:21Z; 125445 in logs/CARRYOVER.md.
- RESULTS: 0 results this run (RESULTS.md has no lines).

## L-meta-125394 (6x6 any-NOT value, T=11026188092, value_max 16, 10515 pts), taken 18:22Z
- plans.py T 12: 49 roots, 0 fails, 3179 nodes (13 certifiable); work/2026-12-03T1600Z/125394/plans12.json.
- topo_sat.py T 13: NOTFOUND (114 shapes). rep_sat S=13 and S=12 (kissat) 18:22-18:30Z unfinished.
- Released out_of_time 18:30Z (pause); added to logs/CARRYOVER.md.

## L-meta-42697 (solid refute: VC of graph 258987200 + parities marks 0,4,1 need > 15 gates), taken 18:30Z
- Lower bound with no certificate generator (as 42691); no calculation run; released out_of_time 18:31Z at the pause.
