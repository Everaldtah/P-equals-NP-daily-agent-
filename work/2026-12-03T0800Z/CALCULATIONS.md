# Calculations, run 2026-12-03T0800Z

## Carryover
- L-meta-127300, L-meta-913: `tools/pnp.sh next --unit` -> paused_dead (08:07Z). Dropped.

## L-meta-127228 (hard value, 235 pts)
Statement: least k with HasCircuitSize 6 f k and minimality, f = testBit 220416132559865838 (tableIndex x);
AND/OR/NOT fan-in 2, NOT counted. Desk upper bound 14 (hub circuit, 2 NOTs).
- `CAP4=9 python3 tools/ge/gedb.py 220416132559865838` (58 s): certifiable bound b=10: gate elim one on x0 ->
  5-input T=324673338 b=9 -> 4-input T=23668 leaf 8.
- `PB_CHECK=1 python3 tools/ge/fanchk.py T 9` (1.7 s): restrictions needing >= 9: x0=0, x1=0, x2=1, x4=0 -> FAN1 0:or,1:or,2:and,4:or sound at S=10.
- 08:08Z started: synth.py 6 T 10 (kissat, FAN1), synth.py 6 T 11 (kissat), cgp.py 6 T 12 3000 1, cgp.py 6 T 13 3000 2.
- synth.py 6 T 10 (kissat, FAN1 0:or,1:or,2:and,4:or): UNSAT in ~60 s -> value >= 11.
- `PB_CHECK=1 fanchk.py T 10` (33 s): x0=0 (5-input 324673338) NEEDS>=10 (5.7k PB states), x4=0 (323880942) NEEDS>=10;
  x0=1 inessential input skipped; all others less. -> value >= 11 certifiable ('one' on x0 + PB 5-input leaf val 10).
  pbgen.py 5 324673338 10 -> 204542 bytes; 5 323880942 10 -> 204615 bytes. Test build of leaf_x0.lean started 08:11Z.
- 08:11Z: killed cgp13; started synth.py 6 T 11 kissat FAN1=0:or,4:or (s11f.out).

## L-meta-125278 (hard value, 173 pts)
Statement: least k: 6x6 table 2901559154 (testBit (6i+j)), one active row and column, FanInTwo, ReadsBack 12, any NOTs,
Represents, size <= k, and every such circuit has size >= k. Desk bound 16 (monotone minimum).
- `bash tools/v6/vscreen.sh 2901559154 125278 1` (1.6 s): K1=9: 0 roots, K1=10: 0 roots, K1=11: 37 roots 1167 nodes, no FOUND -> value >= 12.
- 08:19Z: K1=12 search `NN=6 NT=1 vnrange.py 2901559154 12 s 2` for s=0,1 (m12_s.log).
- (127228) Test build `lake env lean leaf_x0.lean` (PB 5-input 324673338 val 10, 204 KB): PASS, 11:03 wall, 575 s user, max RSS 5.39 GB (machine loaded with 5 other processes).
- (127228) g1 = f|x0=1 does not depend on x4; as a 4-input function (table 4895) its exact size is 5 (gelib.exact).
- (125278) by 08:27Z K1=12: 49 roots done, 487k nodes, no FOUND (so if value were 13 the K1=12 tree is far over the kernel budget).
- (125278) K1=12 finished 08:31Z: all 49 roots refuted, 487k nodes, no FOUND -> value >= 13; K1=12 tree far over the ~60k-node kernel budget. Released out_of_time 08:31Z.

## L-meta-125022 (hard value, 373 pts)
Statement: least k: 6x6 one-active-row-and-column table 17753865830, FanInTwo, ReadsBack 12, notCount <= 1, size <= k
and minimal. Desk bound 16 (monotone minimum).
- vscreen.sh 17753865830 (1 s): K1=9,10: 0 roots; K1=11: 37 roots, 1710 nodes, no circuit -> value >= 12.
- 08:32Z: K1=12 search in 2 processes (125022/m12_s.log).
- (125022) K1=12 (2 processes, 4 min): 49 roots, 675k nodes, no circuit -> value >= 13, tree far over the kernel budget. Released out_of_time 08:36Z.

## L-meta-125047 (hard value, 718 pts)
Statement: as 125022 with table 19788672929 (one-NOT, 6x6 one active row and column). Desk 16.
- screen12.sh (new tools/v6/screen12.sh): K1=9: 0 roots; K1=10: 6 roots, 49 nodes; K1=11: 44 roots, 18249 nodes, no circuit -> value >= 12.
- 08:38Z K1=12 in 2 processes.

## L-meta-76434 (solid refute, 105 pts)
Statement: no Monotone2, ReadsBack 12 circuit of size <= 16 Represents the side-six table 67951279370 (rows 010100/001011/110001/101100/010010/111111).
Merged twin of the 17 version: L_meta_67132 (17 gates).
- 08:41Z: `MONO=1 SYM=1 promise_sat.py rep 6 6 67951279370 16` (cadical) started (76434/ps16.out). (127228 cgp12 killed 08:41Z, NOTFOUND by then.)
- (127228) 08:45Z killed the plain kissat S=11 (37 min, no answer); FAN1 run continues.
- (76434) 08:45Z: MONO=1 SYM=1 DROPWIRE=5 promise_sat rep 6 6 T 15 (row 5 is full: OR r5 last; ps15d.out).
- (125047) K1=12 finished 08:59Z (23 min wall, 2 processes): 56 roots, 4.58M nodes, no circuit -> value >= 13, not certifiable. Released out_of_time 08:59Z.

## L-meta-125255 (hard value, 598 pts)
Statement: least k: 6x6 one-active-row-and-column table 1321587134, FanInTwo, ReadsBack 12, any NOTs, size <= k, minimal. Desk 16.
- screen12.sh: K1=9,10: 0 roots; K1=11: 37 roots, 1078 nodes, no circuit (value >= 12). 08:59Z K1=12 in 2 processes.
- (125255) K1=12 (2.4 min): 49 roots, 361k nodes, no circuit -> value >= 13. Released out_of_time 09:02Z.
- (125496) screen12: K1=9: 0; K1=10: 7 roots 568 nodes; K1=11: 45 roots 83074 nodes, no circuit (value >= 12). K1=12 running from 09:04Z.
- (76434) S=16 (full) and DROPWIRE=5 S=15: both unfinished after 27 / 24 min (cadical). Released out_of_time 09:09Z (a refute needs a certified monotone lower bound 17; no generator).
- (127228) 09:09Z: synth.py S=11 FAN1=0:or,4:or with cadical153 (s11c.out) and maplechrono (s11m.out).
- (125496) 09:13Z: MONO=0 SYM=1 promise_sat rep 6 6 19280968448 12 (ps12.out) alongside the mirror.
- (127228) synth.py 6 T 11 kissat FAN1=0:or,4:or: UNSAT after 67 min (08:11-09:18Z) -> value >= 12. Certifying 12 needs 'one' on x0 with a 5-input PB leaf of val 11 (~3 MB): not possible. Released out_of_time 09:18Z.

## L-meta-124778 (hard value, 544 pts)
Statement: least k: 6x6 one-active-row-and-column table 5405181370, one NOT, FanInTwo, ReadsBack 12, size <= k, minimal. Desk 18.
- screen12.sh: K1=9,10: 0 roots; K1=11: 37 roots 1567 nodes, no circuit (value >= 12). K1=12 from 09:18Z.
- (124778) K1=12 (3.7 min): 49 roots 608k nodes, no circuit -> value >= 13. Released out_of_time 09:22Z.

## L-meta-125343 (hard value, 634 pts)
Statement: least k: 6x6 one-active-row-and-column table 7036029572, any NOTs, FanInTwo, ReadsBack 12, size <= k, minimal. Desk 15.
- screen12.sh: K1=9,10: 0 roots; K1=11: 37 roots 2108 nodes, no circuit (value >= 12). K1=12 from 09:22Z.
- (125343) K1=12 (4 min): 49 roots 716k nodes, no circuit -> value >= 13. Released out_of_time 09:27Z.
- (125496) 09:28Z killed ps12 SAT (unfinished 15 min).

## L-meta-134170 (hard prove, 280 pts)
Statement: ∃ C, FanInTwo C ∧ ReadsBack 12 C ∧ notCount C ≤ 1 ∧ C.size ≤ 14 ∧ Represents (6x6 table 7677270100) C. Known route 16.
Table rows 001010/100001/101110/011001/100100/111000.
- mirror NT=1 K1=11: 37 roots 1583 nodes, no circuit (so >= 12).
- 09:27Z: vnrange K1=13 (2 processes), K1=14 (1 process) looking for FOUND; promise_sat MONO=0 MAXNOT=1 SYM=1 rep 6 6 T 14 (new MAXNOT env).
- (134170) 09:39Z: killed mirror K1=13/14 (no root finished in 11 min); started promise_sat S=14 MAXNOT=1 with maplechrono and glucose4.
- (134170) tools/v6/emit_onenot.py tested on the merged 16-gate monotone circuit (skeleton copy with bound 16): builds in 12 s.
- (125496) K1=12 finished 09:55Z (53 min, 2 processes): 56 roots, 15.0M nodes, no circuit -> value >= 13. Released out_of_time 09:55Z.

## L-meta-133912 (hard prove, 219 pts)
Statement: ∃ C, FanInTwo, ReadsBack 12, notCount <= 1, size <= 14, Represents 6x6 table 2845780865 (rows 100000/011101/010011/111001/100101/010000). Known route 16.
- 09:56Z: promise_sat MONO=0 MAXNOT=1 SYM=1 rep 6 6 T 14 (cadical, maplechrono).
- (134170) 09:57Z killed glucose4 S=14 run (19 min, no answer) to free a core.
- 10:02Z: killed maplechrono S=14 runs of 134170 (24 min) and 133912 (6 min); started tools/v6/notin_sweep.sh T 13 120 (NOT on one input k=0..11, monotone S=13; new promise_sat env NOTIN=k) for both tables.
- (134170, 133912) notin_sweep.sh T 13 120 for k=0..11: all 24 runs timed out at 120 s (10:01-10:25Z), no SAT.
- (134170) promise_sat MAXNOT=1 S=14 cadical: 09:28-10:31Z, unfinished. Released out_of_time 10:31Z.
- (133912) promise_sat MAXNOT=1 S=14 cadical: 09:56-10:31Z, unfinished. Released out_of_time 10:31Z.

## Summary
0 results. 11 units taken, all released out_of_time; carryovers 127300 and 913 were paused_dead.
