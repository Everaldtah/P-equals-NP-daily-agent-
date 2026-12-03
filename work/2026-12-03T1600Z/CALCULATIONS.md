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
