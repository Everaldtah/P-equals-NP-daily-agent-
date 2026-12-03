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
