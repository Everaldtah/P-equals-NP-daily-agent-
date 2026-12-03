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
