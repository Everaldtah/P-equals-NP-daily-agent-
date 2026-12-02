# Calculations, run 2026-12-02T0800Z

## L-meta-124975 (hard value, 125 pts): one-NOT 6x6 table 19989399696, value_max 14
Template: least k with (exists fan-in-2 ReadsBack-12 circuit, notCount <= 1, size <= k, representing the 6x6
one-a-side table bit (6i+j) of 19989399696) and (every such circuit has size >= k).
- Mirror search (tools/v6/vnrange.py T 11 st 3, NN=6, 3 processes, 10 s): K1=11: 44 roots, 34481 nodes, all refuted => value >= 12.
- SAT for a 12-gate circuit: tools/promise_sat.py rep 6 6 19989399696 12 (SYM=1; MONO=0 any NOTs, and MONO=1): started 08:05Z.
- Memory test: tools/v6/v6plan.py T 11 1500 (60 decls) + v6file.py (k=12, dummy witness) = 124975/t11.lean (123 KB),
  run like the checker: systemd-run MemoryMax=6.5G, taskset 2 cores, lake env lean (124975/memtest.sh). Started 08:07Z.

## L-meta-19159 (solid prove, 109 pts): gap between general and monotone size on the n x n one-a-side promise > 2n-5
- 19159/sweep.py 3: every 3x3 table up to row/col perms and transpose (24 nonconstant classes), least general size g
  (promise_sat MONO=0) and least monotone m (MONO=1): max m-g = 1 (tables 27, 78, 94, 118, 238, 239, 255). Need 2. Output sweep3.log.
- n=4 non-equality (mask 31710): general 8 (hand: 4 AND, 3 OR, 1 NOT). Monotone: SAT at 11
  [or 0 4, or 1 5, or 2 6, or 8 10, and 8 10, or 3 12, or 7 13, and 9 14, or 9 14, and 11 16, or 15 17] (19159/neq4_m11.log, ~7 min);
  mirror vnrange NN=4 NT=0: K1=8 457 nodes, K1=9 73877 nodes, K1=10 3327117 nodes, all refuted => monotone exactly 11. Gap 3 < 4.
- Released missing_lemma 08:18Z.
- (124975) 12-gate SAT runs killed unfinished after 17 min. Memory test: lean single-threaded (96% CPU), RSS capped at
  6.5 GB (no swap used: mapped oleans), still building after 15 min. Released out_of_time 08:22Z.

## L-meta-124603 (hard value, 101 pts): one-NOT 6x6 table 179383364, value_max 14
- Mirror vnrange.py NN=6 T K 0 1: K1=9: 0 roots. K1=10: 1 root, 442 nodes. K1=11: 38 roots, 49223 nodes, all refuted => value >= 12.
- K1=12 run started 08:17Z, killed at 08:22Z (roots 0-15 refuted, 13k-37k nodes each). Released out_of_time.

## L-meta-124811 (hard value, 150 pts): one-NOT 6x6 table 6661853679, value_max 16
- Mirror NN=6: K1=9 0 roots; K1=10 2 roots, 92 nodes; K1=11 39 roots, 48978 nodes, all refuted => value >= 12. Released out_of_time.

## L-meta-59560 (solid refute, 37 pts): one NOT shortens edge detection, 8 vertices 19 edges
- No calculation: needs a monotone lower-bound certificate. Released missing_lemma.

## L-meta-125262 (hard value, 111 pts): 6x6 table 1876247781, AND/OR/NOT (any number of NOTs), value_max 16
Template: least k with (exists FanInTwo, ReadsBack 12 circuit of size <= k representing table) and (every such has size >= k).
- Mirror vnrange.py NN=6 (NT=1 = NOT allowed at every gate): K1=9: 0 roots. K1=10: 0 roots. K1=11: 37 roots, 1371 nodes, all refuted => value >= 12.
- K1=12 search (3 processes, s12_*.log) and promise_sat rep 6 6 T 12 (SYM=1) started 08:24Z.
- New tool tools/v6/v6file_free.py: v6file.py + final theorem without notCount, wit_nots dropped (format of merged V_meta_123577__k10).
- Test file 125262/test12.lean (plan11 = 3 decls, dummy witness) building to check the lower-bound part.
- test12.lean (lower bound K1=11 with a dummy witness): lake env lean 1:52 wall, max RSS 8.8 GB (incl. mapped oleans); only error = wit_rep (dummy witness), so v6file_free.py output is right.
- K1=12 (s12_*.log, 4 min): 49 roots, 704665 nodes, all refuted => value >= 13. Kernel file at K1=12 far too big. Released out_of_time.

## L-meta-125299 (hard value, 141 pts): 6x6 table 4433861375, any NOTs, value_max 15
- tools/v6/vscreen.sh: K1=9 0, K1=10 0 roots; K1=11 38 roots 1030 nodes refuted. K1=12 (4 procs, 4.5 min): 49 roots, 596058 nodes, all refuted => value >= 13. Released out_of_time.

## L-meta-125372 (hard value, 150 pts): 6x6 table 8882701836, any NOTs, value_max 15
- vscreen: K1=9 0; K1=10 1 root, 214 nodes; K1=11 38 roots, 46063 nodes, all refuted => value >= 12. Released out_of_time.

## L-meta-125345 (hard value, 122 pts): 6x6 table 7240516300, any NOTs, value_max 16
- vscreen: K1=9 0, K1=10 0 roots; K1=11 37 roots 1291 nodes refuted; K1=12 (4 procs, 5 min) 49 roots 515785 nodes all refuted => value >= 13. Released out_of_time.

## L-meta-124789 (hard value, 144 pts): one-NOT 6x6 table 5907931557, value_max 18
- vscreen: K1=9 0, K1=10 0 roots; K1=11 37 roots 1773 nodes refuted; K1=12 (4 procs, 5 min) 49 roots 885556 nodes all refuted => value >= 13. Released out_of_time.

## L-meta-25454 (hard prove, 227 pts): complement of an n x n monotone-s table costs <= s + 2n - 4 (n >= 3)
- 19159/comp3.py on sweep3.log (exact monotone sizes of all 3x3 classes; all-false 0 gates, all-true 1 gate):
  max of m(complement) - m(table) = 2 (tables 1, 10, 79, 84 and the all-false table): the n=3 case holds with equality.
- No general argument; released missing_lemma.

## L-meta-124155 (hard value, 153 pts): monotone 6x6 table 3109051746, value_max 19
- Mirror NN=6 NT=0: K1=9, 10: 0 roots; K1=11: 1 root, 490 nodes; K1=12: 1 root, 78394 nodes, refuted => value >= 13. K1=13 killed after 10 min. Released out_of_time.

## L-meta-125448 (hard value, 121 pts): 6x6 table 15787934791, any NOTs, value_max 16
- vscreen: K1=9, 10: 0 roots; K1=11 37 roots 1673 nodes refuted; K1=12 (4 procs, 5 min) 49 roots 631117 nodes all refuted => value >= 13. Released out_of_time.

## L-meta-124870 (hard value): one-NOT 6x6 table 8555115068, value_max 21
- vscreen: K1=9 0; K1=10 6 roots 89 nodes; K1=11 44 roots 35674 nodes all refuted => value >= 12. Released out_of_time.

## L-meta-124809 (hard value, 131 pts): one-NOT 6x6 table 6629817655, value_max 23
- vscreen: K1=9, 10: 0 roots; K1=11 37 roots 1059 nodes refuted; K1=12 (4 procs, 5 min) 49 roots 417101 nodes all refuted => value >= 13. Released out_of_time.

## L-meta-125017 (hard value, 133 pts): one-NOT 6x6 table 16285185663, value_max 16
- vscreen: K1=9, 10: 0 roots; K1=11 38 roots 1449 nodes refuted; K1=12 (4 procs, 5 min) 49 roots 836693 nodes all refuted => value >= 13. Released out_of_time.

## L-meta-125296 (hard value, 135 pts): 6x6 table 4255413576, any NOTs, value_max 16
- vscreen: K1=9, 10: 0 roots; K1=11 37 roots 1352 nodes refuted; K1=12 (3 procs, 5 min) 49 roots 610656 nodes all refuted => value >= 13. Released out_of_time.

## L-meta-125295 (hard value, 133 pts): 6x6 table 4106408566, any NOTs, value_max 15
- vscreen: K1=9, 10: 0 roots; K1=11 37 roots 1464 nodes refuted; K1=12 (3 procs, 2 min) 49 roots 468168 nodes all refuted => value >= 13. Released out_of_time.

## L-meta-127154 (hard value, 123 pts): exact circuit size of 6-input function 6872436953579389166, value_max 13
- tt_multi.py 6 T 9 / 10 / 11 (AND/OR/NOT, cadical153): all unfinished after 4 min, killed. Released out_of_time.

## L-meta-127207 (hard value, 112 pts): exact circuit size of 6-input function 17279748776509033472 (0xefcdfff5cfcfcc00), value_max 13
- tt_multi.py 6 T S (AND/OR/NOT): S=7 UNSAT (10 s), S=8 UNSAT (about 1 min) => value >= 9. S=9, 10 started 09:58/10:00.
- Merged 6-input value files (e.g. V_meta_100071__k9, 57 KB) prove the lower bound by gate elimination (size_ge_add_one/two_of_restrict
  over restrictions down to 3 inputs) plus a tiny LRAT (LinkN2) at the bottom; no generator here.

## L-meta-125147 (hard value, 131 pts): one-NOT 6x6 table 11496367374, value_max 16
- vscreen: K1=9 0; K1=10 6 roots 64 nodes; K1=11 44 roots 26627 nodes refuted => value >= 12. v6plan T 11 1500: 47 decls.
- K1=12: vnrange T 12 st 4 (st=0..3) + st 20/24/28 step 12 for the tail: 56 roots, 7281421 nodes, all refuted (heavy 9-wire roots 0.8-1.3M nodes, 5-12 min each) => value >= 13. Released out_of_time.
- (127207) S=9 and S=10 killed unfinished after 3-4 min. Released out_of_time.

## L-meta-127210 (hard value, 126 pts): exact circuit size of 6-input function 17366725700555834695, value_max 13
- tt_multi.py 6 T 7: UNSAT; 6 T 8: UNSAT (40 s) => value >= 9. Released out_of_time.

## L-clb-186 (solid refute, 30 pts): no shared monotone <= 17-gate circuit for 4x4 mask 4680 and its complement
- promise_sat.py rep 4 4 4680 S, MONO=1 JOINT=1 SYM=1: S=16 cadical153, S=17 cadical153 / glucose4 / maplechrono: all unfinished after 15-17 min (10:02-10:19Z), killed. Released missing_lemma.

## L-meta-19144 (solid prove, 53 pts): <= 160-gate AND/OR/NOT circuit for a random 32x32 promise table (desk 207)
- Taken 10:19Z, released out_of_time at once (no time left in the run).

## L-meta-17625 (hard prove, 150 pts): C4-free two-level replacement, step 2 of 2
- No calculation (research family). Released missing_lemma.

## L-meta-124699 (hard value, 131 pts): one-NOT 6x6 table 2307936689, value_max 15
- vscreen: K1=9, 10: 0 roots; K1=11 37 roots 3051 nodes refuted; K1=12 (4 procs, 2.5 min) 49 roots 853845 nodes all refuted => value >= 13. Released out_of_time.

## L-meta-124365 (hard value, 101 pts): monotone 6x6 table 10668366378, value_max 21
- Mirror NN=6 NT=0: K1=9, 10: 0 roots; K1=11 1 root 261 nodes; K1=12 1 root 50886 nodes, refuted => value >= 13. Released out_of_time.

## L-meta-124712 (hard value, 131 pts): one-NOT 6x6 table 2845780865, value_max 19
- vscreen: K1=9, 10: 0 roots; K1=11 37 roots 1261 nodes refuted; K1=12 (4 procs, 5 min) 49 roots 539417 nodes all refuted => value >= 13. Released out_of_time at the pause.

## L-meta-127447 (hard value, 120 pts): exact circuit size of 6-input function 4601904762899180202, value_max 14
- tt_multi.py 6 T 7: UNSAT; 6 T 8: UNSAT (40 s) => value >= 9. Released out_of_time at the pause (10:31Z).

## L-meta-127308 (hard value, 121 pts): exact circuit size of 6-input function 3588311776014464, value_max 13
- tt_multi.py 6 T 7: UNSAT; 6 T 8: UNSAT (50 s) => value >= 9. Released out_of_time at the pause (10:32Z).

## Run summary
- 0 results. 30 units taken and released. 18 of 18 6x6 tables searched at K1=12 had value >= 13.
