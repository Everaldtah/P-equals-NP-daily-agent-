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
- sa6 calibration: 139165 S=13 (desk bound) seed 9: SAT in < 100 CPU s (7.2e8 it): and 2 4;or 2 3;and 4 5;or 7 8;not 6;or 1 5;and 11 9;and 0 10;not 12;and 6 8;and 3 13;or 14 16;or 17 15
- 16:32Z: sa6 S=k seed 2, 900 CPU s each (about 1.4e10 iterations), all NOTFOUND best=1 (one row wrong):
  139165 (S=12), 16767 (S=12), 17055 (S=11), 17262 (S=12). The desk bounds k+1 are found by sa6 in < 100 s (139165).
  Released the four as statement_seems_false (k-gate circuit not found; k+1 is likely optimal).

## L-meta-139146 (solid prove, 2169 pts; taken 16:33Z, lease b7d36e63)
Statement: circuit of at most 11 gates for six-input table 1083303212990659288 (desk has 12).
- 16:33Z: sa6 S=11 seeds 1,2 (900 CPU s); `KISSAT=/tmp/kissat/build/kissat timeout 5400 python3 tools/ge/synth.py 6 1083303212990659288 11`.

## L-meta-136547 (solid refute, 148 pts; taken 16:33Z)
Statement: ¬ (∀ t, HasCircuitSize 10 (edge function of 0-3 0-7 1-2 1-6 2-9 3-9 4-5 4-9 5-9 6-7 6-8 7-8 8-9) t → 18 ≤ t).
- `python3 tools/c4star.py <skeleton> OUT`: n 10, E 13, vc 6 (0,1,4,6,7,9), star circuit 18 = B: star >= B. Needs a 17-gate
  circuit beating the star bound (never seen on these graphs). Released statement_seems_false at once (NOTES rule).

## L-meta-136976 (solid prove, 805 pts; taken 16:33Z): 10-vertex C4-free edge function needs >= 19 AND/OR/NOT gates.
- Lower bound over all circuits on 10 inputs (positive twin of the refute kind): no certificate method in reach. Released missing_lemma.

## L-meta-135852 (solid prove, 9387 pts; taken 16:33Z, lease 4115cb49)
Statement: 6x6 table 4106408566, fan-in-two AND/OR/NOT circuit with at most 14 gates (desk has 15).
Rows (col 0 first): 011011 100100 101101 000011 001011 110000.
- sa6 n=12: S=15 40 CPU s NOTFOUND best=1; S=14 40 s NOTFOUND best=1.
- 16:36Z: `KISSAT=/tmp/kissat/build/kissat CNF=135852/kK.cnf timeout 7000 python3 tools/v6b/mn2_sat.py 4106408566 14 K`, K=5,6,7,8.
- 16:35Z: killed 135986 mn2 K=8 (ran 31 min, unfinished) to free a core.
- 16:38Z: harvest.py (1259 merged 6x6 circuits, work/.../harvest.json) + permmatch.py 4106408566: no match (1,036,800 variants); permmatch 17686753863 (135986): see below
  permmatch 17686753863: one match, L_meta_67382 size 20 (no help for <= 14).
- New tools/sa66.c (SA over mn2-style OR-term nodes): fails even on T=67 S=4 K=3 (a 4-gate table): landscape too rough; not used.
  tools/sa6.c and sa66.c RNG changed to xorshift64* (the plain xorshift low bits were correlated). sa6 (new RNG) n=12 on
  4106408566: S=16 and S=15, 30 CPU s each, NOTFOUND best=1.
- Hand: 135852 rows P={1,2,5} = col0 support, Q={0,3,4} = col4 support; AND(r1|r2|r5|c4|c5, r0|r3|r4|c0) covers
  P×{c0} ∪ Q×{c4,c5} (9 cells, 8 gates); mux form c0&P | (c4|c5)&¬P is 7 gates. Best hand total so far 18 gates.
- 17:00Z: 139146 sa6 (old RNG) S=11 seeds 1,2, 900 CPU s each: NOTFOUND best=1. Relaunched with the new RNG, seeds 11,12, 700 s.
- 17:01Z: released L-meta-135986 out_of_time (mn2 K=6,7 17 min, K=8 31 min, seed 7, unfinished; dropped: 3 runs of search failed).

## L-lib-17230 (solid prove, 742 pts; taken 17:01Z, lease fe5adb2c)
Statement: circuit of at most 11 gates for six-input table 17582035355803033941 (desk has 12).
- 17:01Z: sa6 (new RNG) S=11 seed 21, 900 CPU s.
- 135852/cover.py (min-cost cover of the 17 ones by unshared mixed-AND nodes AND(R1|C1,R2|C2) and NOT(R|C) nodes + ORs):
  1237 nodes, min cost 18: AND(r1|r2|c4|c5, r0|r3|r4|c0|c3) + AND(r5|c2|c5, r0|r2|r4|c0|c1) + AND(r0,c1). Sharing r0|r4|c0
  between the two big terms gives 16. cover2.py: no two-node cover with estimated (shared) cost <= 16.
- 17:28Z: 139146 sa6 new RNG seeds 11,12 (700 CPU s): NOTFOUND best=1. 135852: added mn2 K=6,7 with OUTOP=1 (OR output) SEED=3.
- 17:32Z: 17230 sa6 S=11 seed 21 900 CPU s NOTFOUND best=1 (1.48e10 it). Released statement_seems_false.
- 17:35Z: 139146 kissat synth.py S=11 (full, no depth bound) killed after 62 min wall (~30 CPU min), unfinished.
  Released 139146 statement_seems_false. 135852 mn2 K=8 (default seed) killed after 60 min wall, unfinished.

## L-meta-133912 (hard prove, 14400 pts; taken 17:33Z, lease 97489889)
Statement: 6x6 table 2845780865, circuit with at most 14 gates and at most one NOT gate (known 16; lower evidence 12).
Rows: 100000 011101 010011 111001 100101 010000. permmatch (1259 merged circuits): no match.
- cover.py: unshared mixed-AND cover min cost 18: AND(r1|r4|c1, r2|r5|c3|c5) + AND(r1|r3, c1|c2|c5) + AND(r2|c0, r0|r3|r4|c4|c5).
- 17:35Z: `MAXNOT=1 KISSAT=/tmp/kissat/build/kissat CNF=133912/kK.cnf timeout 4000 python3 tools/v6b/mn2_sat.py 2845780865 14 K`, K=6,7.
- 135852 window searches (mn2 env FIXED = kept prefix, S = new gates): F1 = mux "or 1 2;or 12 5;not 13;and 6 13;or 10 11;and 16 14;or 15 17"
  (7 gates, P×c0 ∪ Q×{c4,c5}) with S=7, K=3,4,5: UNSAT each (seconds). F2 = big AND "or 1 2;or 12 10;or 13 11;or 0 4;or 15 6;
  or 16 3;or 17 9;and 14 18" (8 gates) with S=6, K=3,4,5: UNSAT. So no 14-gate circuit extends either prefix (with K<=5 new nodes).
  Validation F1 S=9 K=5: unfinished in 300 s.

## L-meta-98963 (solid prove, 14400 pts; taken 17:47Z, lease 610b64f1)
Statement: one fan-in-two circuit of at most 13 gates with a wire for table 1521995944239790079 (T1) and one for
18446744051982065888 (T2) on 6 inputs (each has exact size 7; sum 14).
- T1 = 0x151f373f55ff77ff, all inputs negative unate; T2 = 0xfffffffaf0f0e0e0, monotone.
- sa6 single tables: T1 S=6 NOTFOUND, S=7 SAT "and 4 0;or 6 1;and 0 3;and 5 2;or 8 9;and 10 7;not 11";
  T2 S=6 NOTFOUND, S=7 SAT "or 0 4;or 1 6;or 6 3;and 7 2;or 8 2;and 10 5;or 11 9".
- NEW sa6 -DTWO (two outputs; /tmp/sa6m T1 T2 S secs seed): S=14 30 CPU s NOTFOUND best=2 (!).
- 17:50Z: sa6m S=13 seeds 1,2, 700 CPU s.
- tools/ge/synth.py got env FIXED (kept prefix gates as free wires). Check: FIXED=<T1 7-gate circuit>, T2 S=6: UNSAT (20 s);
  S=7: SAT "or 0 9;or 4 13;or 3 14;or 7 14;and 2 16;and 5 15;or 17 18".
- 17:57Z: 98963/pairloop.sh: for many distinct 7-gate circuits of one table (sa6, seeds 100..), exact synth of the other
  in 6 new gates on top (kissat). Both directions. Log: 98963/pair_t1first.log, pair_t2first.log.
- 18:11Z: t1first loop stopped after 51 T1 circuits (all UNSAT; T1's 7-gate circuits all look like NOT((x1|x0x4)&(x0x3|x2x5)) reordered). Started t1e8: T1 in 8 gates (sa6), T2 in 5 new gates.
- 135852 hand circuit, 17 gates, verified by tools/chk66.py (OK): "or 1 2;or 12 5;not 13;and 6 13;or 10 11;and 16 14;or 15 17;
  and 9 12;or 0 4;or 20 2;or 8 11;and 21 22;or 0 5;and 24 7;or 18 19;or 26 23;or 27 25". Pipeline test: emit_anynot.py on the
  skeleton with 14 -> 17 (135852/skel17.lean -> test17.lean), `lake env lean`: PASS (no errors, 1:14 wall).
