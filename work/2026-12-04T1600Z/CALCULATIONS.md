# Calculations, run 2026-12-04T1600Z

## L-meta-135986 (solid prove, 1672 pts; taken back from CARRYOVER 16:04Z, lease f3668448)
Statement: ∃ C, FanInTwo C ∧ ReadsBack 12 C ∧ C.size ≤ 14 ∧ Represents (6x6 table 17686753863) C (any NOTs).
Rows 111000 100100 111001 101100 011110 000010.
- 16:04Z: `KISSAT=/tmp/kissat/build/kissat SEED=7 CNF=135986/kK.cnf timeout 7200 python3 tools/v6b/mn2_sat.py 17686753863 14 K`, K=6,7,8.

## L-meta-139165 (solid prove, 710 pts; taken 16:04Z, lease ee688537)
Statement: a circuit of at most 12 gates (AND/OR/NOT fan-in 2) for six-input table 18082139486287805247 (desk has 13).
- 16:05Z: `timeout 1500 python3 tools/ge/cgp.py 6 18082139486287805247 12 3000 11`.

## L-lib-17055 (solid prove, 294 pts; taken 16:05Z, lease 3fcdd40d)
Statement: circuit of at most 11 gates for six-input table 15734169946234748979 (desk has 12).
- 16:05Z: `timeout 1500 python3 tools/ge/cgp.py 6 15734169946234748979 11 1500 5`.

## L-lib-16767 (solid prove, 499 pts; taken 16:05Z, lease 93fd6db2)
Statement: circuit of at most 12 gates for six-input table 361700910281293994 (desk has 13).
- 16:05Z: `timeout 1500 python3 tools/ge/cgp.py 6 361700910281293994 12 1500 5`.

## L-lib-17262 (solid prove, 594 pts; taken 16:05Z, lease a1a78708)
Statement: circuit of at most 12 gates for six-input table 2241700851460087560 (desk has 13).
- 16:05Z: `timeout 1500 python3 tools/ge/cgp.py 6 2241700851460087560 12 1500 5`.

## New tool tools/sa6.c (C simulated annealing over S-gate fan-in-2 AND/OR/NOT circuits, 64-bit tables)
- Test: `/tmp/sa6 15734169946234748979 12 120 1` (the 12-gate desk bound of L-lib-17055): SAT in 34 CPU s, 5.5e8 iterations:
  and 5 0;and 6 4;and 7 2;not 8;or 2 6;or 1 3;and 1 3;and 10 4;not 11;or 9 12;or 13 14;and 16 15
- 16:08Z: sa6 S=k seed 2, 900 s, on 17055 (S=11), 139165, 16767, 17262 (S=12).
- 16:06Z: also `DEPTH=5/6 KISSAT=... synth.py 6 15734169946234748979 11` (17055).
- 16:09Z: killed the DEPTH=5/6 synth runs of 17055 (no answer in 3 min; CPU needed for sa6).
- sa6 6x6 mode (n=12) on 135986 (17686753863): S=16 100 CPU s NOTFOUND best=1 (1.3e9 it); S=18 60 s NOTFOUND best=1.
  Sanity: T=1 S=1 SAT (and 0 6); T=67 S=4 SAT. So SA is weak on 6x6 tables (cannot even reach the monotone 17).
- 16:21Z: killed 135986 mn2 K=6, K=7 and sa6 S=14 (ran 17 min); K=8 (seed 7) kept running.
