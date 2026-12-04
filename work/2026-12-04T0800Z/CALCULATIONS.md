# Calculations, run 2026-12-04T0800Z

## L-meta-134170 (hard prove, 12490 pts; lease 9af25de7, issued 07:04:19Z by this handle, handed back by `next`)
Statement: exists C, FanInTwo C, ReadsBack 12 C, notCount C <= 1, C.size <= 14, Represents (fun i j => testBit 7677270100 (6i+j)) C.
Table (row i: cols j = 0..5):
```
001010
100001
101110
011001
100100
111000
```
Known: monotone 16 (desk). Run 22: MAXNOT=1 promise_sat S=14 unfinished (65 min), NOTIN sweep timed out.
- 08:07Z `MAXNOT=1 KISSAT=/tmp/kissat/build/kissat CNF=134170/kK.cnf python3 tools/v6b/mn2_sat.py 7677270100 14 K`, K=6,7
  (5018 vars / 35200 clauses at K=7).

## L-meta-125002 (hard value, 14400 pts; lease fe96a8b8, issued 08:07:02Z)
Statement: six-by-six table 13007514466 needs exactly VALUE AND/OR/NOT gates, at most one NOT (value_max 16).
13 certifiable (work/2026-12-03T1600Z/125002/plans12.json). Earlier: K=5 UNSAT, K=6..8 unfinished 50 min (seed default).
- 08:07Z `SEED=7 MAXNOT=1 KISSAT=... python3 tools/v6b/mn2_sat.py 13007514466 13 K`, K=6,7.

## L-meta-136967 (solid refute, 53 pts; lease f215a98b, taken 08:12Z)
Statement: ¬ (∀ t, HasCircuitSize 10 f t → 19 ≤ t), f = OR of the 14 edges 0-1 0-4 1-8 2-5 2-6 3-8 3-9 4-5 4-7 5-8 6-7 6-9 7-9 8-9
(C4-free). Needs a fan-in-2 AND/OR/NOT circuit of <= 18 gates.
- Minimum vertex cover (136967/vc.py, exhaustive): 6, e.g. {0,2,4,6,8,9}. Star construction: E + vc - 1 = 14 + 6 - 1 = 19.
- By hand: two vertices of a C4-free graph share <= 1 neighbour, so no OR-term of 2+ vertices can be ANDed with two
  different vertices; (x_a ∨ B) ∧ (A ∨ x_b) tricks need a C4. No monotone saving found by hand.
- 08:14Z `nice cgp.py 10 T 18 1400 seed` seeds 1, 2 (T in 136967/T.txt).
- cgp.py seeds 1, 2 (08:14-08:33Z, nice): no 18-gate circuit (no SAT line). Lean template checked with the 19-gate star
  circuit (136967/star19.txt, test19.lean with bound 20): builds, 3:39 wall on a loaded machine. Emitter: 136967/emit.py.
- Released statement_seems_false 08:33Z (E + vc - 1 = 19 looks tight for C4-free graphs).

## L-lib-16394 (solid prove, 130 pts; lease ba4d0b06, 08:30Z)
Statement: HasCircuitSize 6 (testBit 18226156010929672287 (tableIndex x)) 12; known 13.
Table 30 ones; x0 negative-unate (f|x0=1 <= f|x0=0); 16-bit slices by (x4,x5): 0x505f 0x5c50 0x5053 0xfcf0.
- 08:30Z cgp.py 6 T 12 1150 5; 08:33Z `KISSAT=... synth.py 6 T 12`.
- By hand: f = x2 ? (¬x0 ∨ x4x5) : g0, g0(x1,x3,x4,x5) = x4 ? x1x3 : ¬(x3 ∨ x1x5) (table 33155 on inputs x1,x3,x4,x5).
  f = (x2 ∨ g0) ∧ (¬(x0x2) ∨ x4x5) = 6 gates + g0. synth.py 4 33155 S: S=5 UNSAT, S=6 UNSAT, S=7 SAT
  (and 0 1;and 0 3;or 1 5;and 2 4;or 2 6;not 8;or 7 9) -> 13 gates total, the known bound. 12 needs sharing.

## L-meta-136382 (solid prove, 75 pts) 08:56Z
Lower bound: every AND/OR/NOT fan-in-2 circuit for a 10-vertex C4-free edge function needs >= 17. No certificate generator
(merged siblings L_meta_136168/136204/136254 are 260-520 KB). Released missing_lemma at once.

## L-lib-18772 (solid prove, 30 pts; lease f9be5ec7, 09:01Z)
Statement: colour counts for the two-block chain 2- 3- 3+ 6- / 2- 5+ 5+ 5- (closed computation, see logs).
- `python3 18772/chk.py "[[(2,2),(3,2),(3,1),(6,2)],[(2,2),(5,1),(5,1),(5,2)]]"` -> [1375, 4730, 3960] [1, 2, 1] (matches).
- Lean: proof `decide +kernel`; lake env lean 21 s, pnp.sh check passed. PR 175096.

## L-lib-17307 (solid prove, 104 pts; lease 7502ef42, 09:05Z)
Statement: HasCircuitSize 6 (testBit 143745400283529214 (tableIndex x)) 12; known 13. Table 43 ones; x5 negative-unate.
- 09:05Z cgp.py 6 T 12 1400 seeds 1, 2 (L=60); 09:06Z `KISSAT=... synth.py 6 T 12`.

## L-lib-17019 (solid prove, 104 pts; lease 7cdf3717, 09:06Z)
Statement: HasCircuitSize 6 (testBit 18446738553245149708 (tableIndex x)) 12; known 13. 42 ones; x0, x4 positive-unate.
- By hand: f = x5∧(x0∨x2∨x4) ∨ x1∧¬(x2∨x3∨x5) ∨ x0∧(x4 ∨ x3∧¬(x1x2)) (checked by chunks x4,x5): 14 gates as written.
- 09:07Z cgp.py 6 T 12 1400 seeds 1, 2 (L=60).

## L-meta-136805 (solid refute, 178 pts; lease 2e320446, 09:21Z)
Statement: ¬ (∀ t, HasCircuitSize 10 f t → 18 ≤ t), f = edge function of 0-4 0-7 1-5 1-6 2-4 2-9 3-8 3-9 4-5 5-8 6-7 6-9 7-9 8-9.
- Min vertex cover 5 ({1,4,7,8,9}) -> star 14+5-1 = 18; need 17.
- Small C4-free graphs, exact synthesis at star-1 (`136805/small.py`, synth.py): C5 (star 7), P5 (5), C6 (8), C5+pendant (8),
  triangle+path (7): all UNSAT at star-1. The star bound E+vc-1 is tight on every small case.
- Released statement_seems_false 09:24Z.

## L-meta-137057 (solid refute, 148 pts; 09:22Z)
Statement: some fan-in-2 AND/OR/NOT circuit for the 15-edge C4-free graph 0-2 0-3 1-4 1-8 2-5 2-8 3-7 3-9 4-6 4-9 5-6 5-8
6-9 7-8 7-9 has < 20 gates. Min vertex cover 6 -> star 15+6-1 = 20 = the bound. Released statement_seems_false (as 136805).
- L-lib-16394 continued: cgp.py seeds 5 (1150 s), 21, 22 (1900 s, L=60): all NOTFOUND best=(0, 13). synth.py S=12 (kissat)
  ran 08:33-09:24Z unfinished (killed). Released statement_seems_false 09:24Z (13 looks optimal; not proven).

## L-lib-16820 (solid prove, 142 pts; lease 28ec6229, 09:23Z)
Statement: HasCircuitSize 6 (testBit 14757357729476092066 (tableIndex x)) 11; known 12.
- 09:23Z cgp.py 6 T 11 1400 seeds 1, 2 (L=60).

## L-meta-136675 (solid refute, 124 pts; 09:24Z)
13-edge C4-free graph 0-1 0-6 1-7 2-3 2-5 3-9 4-5 4-9 5-6 6-8 7-8 7-9 8-9, asks < 18; vc 6 -> star 18 = bound.
Released statement_seems_false. New tools/c4star.py SKELETON [OUT] does this check (and writes the star proof if star < B).

## L-lib-19311 (solid prove, 30 pts; 09:29Z)
Bead-ring pinned colouring bins (closed computation). Lean `decide +kernel`: 16 s, check passed. PR 175718.
- L-lib-17307: cgp seeds 1, 2 (1400 s each): NOTFOUND best=(0, 13); synth S=12 09:06-09:32Z unfinished (killed).
  Released statement_seems_false 09:33Z.
- L-lib-17019: cgp seeds 1, 2 (1400 s): best (0, 13) and (0, 14). Released statement_seems_false 09:33Z.

## L-meta-135986 (solid prove, 279 pts; lease c7f6befe, 09:32Z)
Statement: ∃ C, FanInTwo C ∧ ReadsBack 12 C ∧ C.size ≤ 14 ∧ Represents (6x6 table 17686753863) C (any number of NOTs).
Table rows: 111000 100100 111001 101100 011110 000010. Merged: monotone 21-circuit L_meta_67382, monotone value 17
(V_meta_124536__k17), any-NOT >= 12 (L_meta_130898).
- 09:33Z `KISSAT=... mn2_sat.py 17686753863 14 K` (no MAXNOT), K = 6, 7. (125002 K=6 run killed 09:33Z to free a core.)
- New tools/v6/emit_anynot.py (emit_onenot without the notCount conjunct); tested on the 20-gate monotone circuit of
  L_meta_67382 with the bound edited to 21: builds in 19 s.

## L-meta-1905 (hard refute, 1340 pts; 09:35Z)
Same unit as 2026-12-03 (logs/2026-12-03-L-meta-1905.md): needs a lower bound over all least monotone circuits. Released missing_lemma at once.

## L-lib-17217 (solid prove, 113 pts; 09:36Z)
HasCircuitSize 6 (testBit 6148751528578528048 (tableIndex x)) 12; known 13.
- 09:36Z cgp.py 6 T 12 1300 seeds 1, 2 (L=60).
- L-meta-134170: lease ended ~09:15Z by someone else (beat 09:12 OK until 09:32, beat 09:17 "no such live lease");
  `next --unit` says "not free to you now (passed)". mn2 K=6,7 at S=14 ran 08:07-09:47Z (100 min) unfinished; killed.
- L-meta-135986: 09:47Z mn2 K=5, 8 added (cores freed from 134170).
- L-lib-16820: cgp seeds 1, 2 (1400 s): best (0, 12) and (1, 11).
- L-lib-16820 released statement_seems_false 09:48Z.

## L-lib-19729 (solid prove, 30 pts; 09:48Z)
Bead-ring bins, closed computation. tools/decide_unit.sh: decide +kernel builds; PR 176107.

## L-lib-19616 (solid prove, 30 pts; 09:51Z)
Bead-ring bins, closed computation. decide +kernel builds; PR 176197.

## L-lib-19891 (solid prove, 30 pts; 09:55Z)
Bead-ring bins, closed computation. decide +kernel builds; PR 176388.
- L-lib-17217: cgp seeds 1, 2 (1300 s): best (0, 14), (2, 10). Released statement_seems_false 09:58Z.

## L-lib-17174 (solid prove, 142 pts; 09:58Z)
HasCircuitSize 6 (testBit 18445336632936343587 (tableIndex x)) 12; known 13.
- 09:58Z cgp.py 6 T 12 1200 seeds 1, 2 (L=60).

## L-meta-139244 (solid prove, 454 pts; 09:59Z)
HasCircuitSize-style: <= 12 gates for 6-input table 9218445857257302778; known 13.
- 09:59Z cgp.py 6 T 12 1200 seeds 1, 2 (L=60).

## L-lib-16631 (solid prove, 134 pts; 10:00Z)
<= 11 gates for 6-input table 18214650397531273079; known 12.
- 10:00Z cgp.py 6 T 11 1200 seed 1 (L=60).

## L-lib-19903 (solid prove, 34 pts; 10:00Z)
Bead-ring bins, closed computation. decide +kernel builds; PR 176549.

## L-meta-137003 (solid refute, 118 pts; 10:03Z)
c4star.py: E 14, vc 6, star 19 = bound 19. Released statement_seems_false.

## L-meta-136773 (solid refute, 94 pts; 10:04Z)
c4star.py: E 14, vc 5, star 18 = bound 18. Released statement_seems_false.

## L-meta-136843 (solid refute, 105 pts; 10:04Z)
c4star.py: E 14, vc 6, star 19 = bound 19. Released statement_seems_false.

## L-lib-16505 (solid prove, 165 pts; 10:05Z)
<= 11 gates for 6-input table 5512208308623327296; known 12.
- 10:05Z cgp.py 6 T 11 1100 seed 1 (L=60).

## L-lib-16966 (solid prove, 130 pts; 10:06Z)
<= 11 gates for 6-input table 17435122964444675584; known 12.
- 10:06Z cgp.py 6 T 11 1100 seed 1 (L=60).

## L-meta-136703 (solid refute, 90 pts; 10:10Z)
c4star.py: E 13, vc 6, star 18 = bound 18. Released statement_seems_false.

## L-lib-20169 (warmup prove, 10 pts; 10:11Z)
Parallel signed paths colour counts, closed computation. decide +kernel builds; PR 176755.

## L-meta-135953 (solid prove, 1692 pts; lease 9bcf963a, 10:14Z)
Statement: ∃ C, FanInTwo C ∧ ReadsBack 6 C ∧ C.size = 9 ∧ C.depth 6 ≤ 5 ∧ C computes 6-input table 17347865768673673198.
- New env DEPTH=d in tools/ge/synth.py (output depth <= d; unary "depth >= t" vars pushed up along selected operands).
- `synth.py 6 T 9` (no depth bound): SAT, or 1 3;and 4 6;and 2 7;or 4 6;or 0 9;or 5 7;not 11;and 10 12;or 8 13 (depth 6).
- `DEPTH=6 synth.py 6 T 9`: SAT (or 1 3;or 4 6;or 0 7;and 4 6;and 2 9;or 5 9;not 11;or 10 12;and 8 13), depth 6 (23 s).
- `DEPTH=5 synth.py 6 T 9`: UNSAT (< 2 min). Symmetry breaking (all gates used, no NOT of NOT, no repeated operand,
  adjacent independent gates ordered) keeps depth, and at the minimum size 9 no gate can be dead or constant.
- CGP dsearch (cgp.py 9-gate tries, depth check): only depth-6 circuits.
- Released statement_seems_false 10:25Z: no 9-gate circuit of depth <= 5 exists (exact search).
- L-lib-17174, L-meta-139244: cgp 2 seeds each 09:58-10:15Z (killed for CPU), no k-gate circuit. Released statement_seems_false 10:25Z.
- L-lib-16631: cgp seed 1 (10:00-10:20Z) printed nothing (killed by timeout under load). Released statement_seems_false 10:25Z.
- L-lib-16505: cgp best (0, 12) = desk bound; L-lib-16966: best (0, 13). Released statement_seems_false 10:25Z.

## L-meta-139219 (solid prove, 242 pts; 10:25Z)
<= 12 gates for 6-input table 18443798189916063928; known 13.
- 10:25Z cgp.py 6 T 12 480 seeds 1, 2 (L=60).

## L-meta-9755 (open prove, 14400 pts; 10:26Z)
HasCircuitSize 10 (edge function of 0-4 0-5 1-2 1-6 2-3 2-7 3-4 3-8 4-9 5-7 5-8 6-8 6-9 7-9) 18. Triangle-free, C4-free,
E 14, vc 6 -> star 19. Asks one below the star bound (as the C4-free refutes). Released statement_seems_false 10:27Z.

## L-meta-136833 (solid refute, 207 pts; 10:26Z)
c4star.py: E 14, vc 6, star 19 = bound 19. Released statement_seems_false.

## L-meta-139208 (solid prove, 363 pts; 10:26Z)
<= 12 gates for 6-input table 10055221863422055170; known 13. cgp.py seed 1, 380 s.
- emit_depth6.py test: skel_test.lean (bound 6) + the DEPTH=6 circuit -> test_d6.lean builds in 21 s.
- L-meta-139219: cgp seeds 1, 2 (480 s): best (0, 13). L-meta-139208: cgp seed 1 (380 s): best (0, 13).

## Pause 10:33Z
All searches killed (125002 mn2 K=7 S=13 SEED=7 08:07-10:33Z unfinished; 135986 mn2 S=14 K=5..8 unfinished).
Released out_of_time: L-meta-125002, L-meta-135986 (in CARRYOVER), L-meta-139219, L-meta-139208 (short, taken late).
Results this run: 7 (RESULTS.md).
