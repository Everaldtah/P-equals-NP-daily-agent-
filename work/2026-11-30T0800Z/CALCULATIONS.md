# Calculations, run 2026-11-30T0800Z

## L-meta-90270 (solid prove, 55 pts)
Statement: some list of <= 21 AND/OR gates (fan-in <= 2, 5 inputs) has a wire equal to each of 19 monotone 5-input
functions with tables [2290649224, 4008636142, ..., 4278118632] (see file skeleton in the fork).
- All 19 tables distinct, none equal to an input or a constant. So 19 of the <= 21 gates are the targets, at most 2 extra.
- Constant / 1-input gates give only copies or constants: useless.
- Program work/2026-11-30T0800Z/m90270.py: targets alone do not close (target 4278118632 = 01|02|12|04|14|24 is not
  a op b for a,b in inputs+targets). Extras: e1 from 174 candidates (a op b over inputs+targets), e2 from a op b over
  inputs+targets+e1; greedy closure check of targets+extras from the inputs. Result: no 1 extra, no 2 extras. 20 s.
- Conclusion: no such list. Released statement_seems_false. Twins 90269 (not open), 90271 (resting) not available.

## L-meta-97440 (hard value, 101 pts): exact AND/OR/NOT size of a 7-input function (3-colourability restriction), max 29
- Table has 71 ones of 128. Exact value needs a certified lower bound near 20+ gates: not feasible. Released missing_lemma.

## L-meta-8423 (solid prove, 60 pts): PG(2,4) incidence, monotone circuit of 122 gates after 2 fixed first gates (124 total)
- Obvious construction: 21 lines x (4 ORs + 1 AND) + 20 ORs = 125. Promise (minimal true / maximal false inputs) gives
  no slack for a monotone circuit: it is the full monotone incidence function. Research-level search; released missing_lemma.

## L-meta-52949 (solid refute, 52 pts): one NOT gate on an 8-vertex, 19-edge edge function
- Needs a certified monotone/one-NOT lower bound on 8 vertices (certificates > 450 KB, see NOTES). Released missing_lemma.

## L-meta-4242 (warmup refute, 13 pts): exists a monotone circuit of <= 62 gates, two wires whose AND is true on PG(2,3)
incident pairs and false on degenerate maximal false inputs (|S|<=2, <=2 missing lines, or 3 collinear points)
- Single-point inputs (p, lines missing p) and single-line inputs force the point-sum / line-sum structure (U_p must contain
  all 4 lines through p); standard cost 13*(3+1)+12 = 64. No construction found by hand. Released missing_lemma.

## L-meta-33659 (solid prove, 54 pts): a TM2 algorithm (treewidth counting of optimal circuit functions). Formalizing a
Turing machine: not feasible in a run. Released missing_lemma.

## L-meta-9792 (open prove, 1027 pts): no monotone circuit <= 53 for the edge function of a C4-free bipartite 13x11 graph, 44 edges
- work/2026-11-30T0800Z/L-meta-9792/g.py: degrees left 2-4, right all 4; no two vertices share 2 neighbours (C4-free).
- Min vertex cover (RC2 MaxSAT): tau = 11 (the right side). Right-star circuit: 44 - 11 + 11 + 10 = 54 = |E| + tau - 1.
- Lower bound at 54 needs a certificate over 24 inputs: infeasible. Released missing_lemma.

## L-meta-18950
- PG(2,3) monotone lower bound >= 63 (two-output form): research-level lower bound. Released missing_lemma.

## L-meta-17171
- TopForm junk-AND structural lemma on an 11-vertex C4-free graph (IsLeastAO hypothesis): research. Released missing_lemma.

## L-meta-95536
- Value unit: exact AND/OR/NOT size of a 7-input function (upper 18). Merged V_meta files (2149, k<=11, n<=6 or 8) use custom search-tree certificates of 120-260 KB with no generator in the repo; no 7-input one merged. Released missing_lemma.

## L-meta-2064
- Warmup refute, PG(2,3) quadrangle-promise circuits: a refutation needs a circuit under 64 that is also least (a lower bound). Released missing_lemma.

## L-meta-93714
- Two outputs (4-vertex Hamiltonian cycle f, triangle g = x0x3x1) in <= 8 AND/OR/NOT gates: tools/tt_multi.py 6 16755818338713600000,9799982325021313024 S gives UNSAT at S=7 and S=8 (90 s); check: f alone SAT at 7, UNSAT at 6. Files work/2026-11-30T0800Z/L-meta-93714/. Released statement_seems_false.

## L-meta-60163
- One-NOT saves nothing, 8 vertices 17 edges: needs a one-NOT lower-bound certificate near 16 gates (infeasible here). Released missing_lemma.

## L-meta-87075
- mono6 positive twin, table 4008241832*2^32+3940608000 (minterms 013 023 123 024 124 034 015 025 035 1345). tt_exact general S=6,7,8 UNSAT (< 60 s), monotone 7,8 UNSAT; m9/m10/g9 unfinished in 3 min. gennot_tt.py 6 8 (7200 vars, 25721 clauses) + cadical --lrat: UNSAT in 70 s, LRAT 377 MB, core 610996 steps / 24.6M hints (work/2026-11-30T0800Z/lrat_core.py): certificate far over 512 KiB. Released missing_lemma.

## L-meta-9753 (open prove, 1026 pts): AND/OR/NOT circuit <= 26 gates for the Heawood graph edge function (Fano incidence,
14 vertices, 21 edges). Star cover gives 21-7+7+6 = 27.
- New tool tools/cegar_circ.py (one-hot operand selectors, rows added from counterexamples). Checks: XOR 4 SAT / 3 UNSAT;
  6-cycle edge function 8 SAT / 7 UNSAT.
- Started 08:24Z: cegar_circ.py 14 "<expr.txt>" 26 with SEED=1,2 (cadical153), 3 (glucose4), timeout 2700 s. Outputs s26_*.out.

## L-meta-8259
- General gate-elimination lemma (cubic graphs, girth >= 7, optimal AND/OR/NOT circuits): research proof over all graphs. Released missing_lemma.

## L-meta-106099
- Value unit, 7-input Hamiltonian-cycle restriction (minterms 235 145 0245 136 236 46 56, upper 18). Merged 5-input k6 value files are already 453 KB (V_meta_70575__k6): a 7-input floor certificate cannot fit. Released missing_lemma.

## L-meta-106208
- Value unit, 7-input Hamiltonian-path restriction (upper 18): floor certificate cannot fit (see L-meta-106099). Released missing_lemma.

## L-meta-104712
- Value unit, 7-input (minterms 24 34 15 035 235 06 36 256, upper 18): exact size well above 6, floor certificate cannot fit. Released missing_lemma.

## L-meta-44835
- mono6 refute, table 4277074624*2^32+4238379136 (minterms 012 013 024 134 234 125 035 235 045 145): general S=6,7 UNSAT, so a monotone lower bound >= 9 would need a certificate far over 512 KiB. Released missing_lemma.

## L-meta-8275
- PG(2,4) incidence <= 124 monotone gates (same family as L-meta-8423; obvious 125): research search. Released missing_lemma.

## L-meta-60091
- One-NOT saves nothing, 8 vertices 16 edges: one-NOT lower-bound certificate infeasible. Released missing_lemma.

## L-meta-42697
- Vertex cover + two parities, mask 258987200 marks 0,4,1, refute (no circuit <= 15): lower bound. tools/vcpar_sat.py 258987200 0 4 1 15 (12683 vars, 220555 clauses): unfinished in 400 s, so no quick SAT for the twin. Released missing_lemma.

## L-meta-20239 (solid prove, 51 pts): RepSizeAtMost 8x8 mask 8080454460742251720 (3-regular, 24 ones) <= 24
Rows: 0{3,6,7} 1{2,4,5} 2{0,1,6} 3{2,3,4} 4{0,2,7} 5{1,3,7} 6{0,1,5} 7{4,5,6}.
- tools/rect_prod_ls.py 8 8 M 200000 seed 1,2 (300 s each): best 25 (gate lists in L-meta-20239/ls*.out).
- 08:48Z started layered_sat.py 8 8 M 15 5 and 13 6 (size 24), timeout 1500 s.

## L-meta-33533
- Randomized counting algorithm on Turing machines (weighted matching chain): research formalization. Released missing_lemma.

## L-meta-105739
- Value unit, 7-input Hamiltonian-cycle restriction (minterms 123 124 234 235 45 36 046 56): tt_exact S=6,7 UNSAT, so value >= 8; floor certificate cannot fit. Released missing_lemma.

## L-meta-9753
- Heawood (Fano incidence) edge function, AND/OR/NOT <= 26 (star 27). CEGAR tool cegar_circ at S=26 (3 runs, seeds 1-3, one seeded with the 21 edge rows + 37 maximal false rows): fewer than 20 iterations in 25 min each, no answer. S=27 sanity run also unfinished: the CEGAR is too slow at this size. Released out_of_time.

## L-meta-105461
- Value unit, 7-input Hamiltonian-path restriction (upper 18): floor certificate cannot fit. Released missing_lemma.

## L-meta-104831
- Value unit, 7-input Hamiltonian-cycle restriction (upper 18): floor certificate cannot fit. Released missing_lemma.

## L-meta-9815
- Open lower bound: no AND/OR/NOT circuit <= 24 for a 14-vertex 19-edge edge function; general-circuit certificate over 14 inputs infeasible. Released missing_lemma.

## L-meta-2034
- Refute of a gate-elimination statement (cubic, girth >= 7): a counterexample needs exact optimal AND/OR/NOT sizes of graph functions (lower bounds). Released missing_lemma.

## L-meta-3786
- Warmup refute = monotone lower bound 44 for the AG(2,3) incidence function (PG(2,3) minus a line: 9 points, 12 lines, 36 edges; point star gives 44 = |E|+tau-1). 21-input monotone certificate at s=43 infeasible. Released missing_lemma.
- 08:52Z also layered 17 4 (cadical) and 15 5 (maplechrono), timeout 1500 s.

## L-meta-2033
- Refute needs a LEAST TopForm circuit (IsLeastAO, a lower bound on an 11-vertex graph) with 2+ junk ANDs under 22 gates. Released missing_lemma.

## L-meta-1895
- PG(2,4) 124-gate family again (refute of a reduction hypothesis): research search, same as L-meta-8423. Released missing_lemma.

## L-meta-42696 (solid prove, 77 pts): vertex cover (mask 258987200, 8 inputs) + taps xor(x0,x4), xor(x4,x1) on covers, <= 15 gates
Edges 04 14 05 25 45 06 16 26 36 46 07 17 37 47 57 67. Incumbent 16 (desk).
- By hand: VC = x6x7*R | P*(x5x6 | x2x7), P = x0x1x3x4, R = (x5 | x0x2x4)(x4 | x0x1). On covers xor(x0,x4) = NOT(x0 & x4),
  xor(x4,x1) = NOT(x1 & x4). Hand circuit: 18 gates.
- 08:53Z vcpar_sat.py 258987200 0 4 1 15 (full search), timeout 2400 s -> t15.out.
- tt_exact VC alone S=10, 11 (AND/OR/NOT): unfinished in 300 s.
- 08:59Z hypothesis search: tt_multi.py 8 (x0x4),(x1x4),VC at S=12, 13 (then + 2 NOT taps = 14, 15), timeout 1200 s -> h12/h13.out.
- Killed layered 17 4 for L-meta-20239 at 08:59Z (CPU).

## L-meta-35656
- One-NOT saves nothing, 8 vertices 15 edges: lower-bound certificate infeasible. Released missing_lemma.

## L-meta-107049
- Value unit, 7-input (f = x6 | g, minterms 024 124 234 015 35 045 145 6, upper 9). tt_exact S=6,7 UNSAT, value 8 or 9. gennot_tt 7 7 (11520 vars) + cadical LRAT: UNSAT, 42 MB, core 94217 steps / 3.1M hints: far over 512 KiB even for the s=7 floor. Released missing_lemma.

## L-pcx-134
- Res(+) lower bound: no refutation of BPHP(5,2) with <= 127 lines (merged upper 158, L_pcx_137): lower bound over all derivations infeasible. Released missing_lemma.

## L-meta-59613
- One-NOT saves nothing, 8 vertices 17 edges: lower-bound certificate infeasible. Released missing_lemma.

## L-meta-107202
- Value unit, 7-input (upper 10): floor certificate at s>=7 on 7 inputs is millions of hints (see L-meta-107049). Released missing_lemma.

## L-meta-106540
- Value unit, 7-input (upper 9): tt_exact S=6,7 UNSAT, so value 8 or 9; floor certificate is millions of hints. Released missing_lemma.

## L-meta-6192
- Gate-elimination step over all bipartite cubic-ish graphs (n >= 30, girth >= 7): research proof. Released missing_lemma.

## L-meta-17681
- C4-free two-level replacement step (research family, see NOTES run 10). Released missing_lemma.
- 09:14Z killed h12; started vcpar_sat ... 16 (sanity: incumbent size), timeout 900 s -> t16.out

## L-meta-48501
- mono6 refute (table 4276677312*2^32+4007716992): needs a monotone lower bound certificate above the general size (>= 9 per run 12 notes for this family): far over 512 KiB. Released missing_lemma.

## L-meta-106508
- Value unit, 7-input (upper 9): floor certificate is millions of hints (see L-meta-107049). Released missing_lemma.

## L-meta-20239
- RepSizeAtMost 8x8 (3-regular, mask 8080454460742251720) <= 24: rect_prod_ls best 25 (2 seeds, 300 s); layered_sat (15,5) and (13,6) cadical unfinished in 1500 s, (17,4) and maplechrono (15,5) killed early. Same picture as L-meta-20290 in run 12: 24 may not exist. Released out_of_time.
- 09:15Z started SYM=1 SOLVER=glucose4 vcpar_sat 15 -> t15g.out

## L-meta-106592
- Value unit, 7-input (upper 9): floor certificate is millions of hints (see L-meta-107049). Released missing_lemma.

## L-meta-106946
- Value unit, 7-input (upper 9): tt_exact S=6,7 UNSAT, value >= 8; floor certificate is millions of hints. Released missing_lemma.

## L-meta-93013
- mono6 positive twin (table 4276677312*2^32+3974686848): needs a general lower-bound certificate at m-1 >= 7 on 6 inputs; s=8 core was 24.6M hints (L-meta-87075), 5-input s=5 files are already 478 KB. Released missing_lemma.
- 09:19Z dual search: tt_multi MONO=1 8 [E, x0|x4, x1|x4] S=12,13 (dual circuit + 2 NOTs = S+2) -> d12/d13.out
- 09:21Z killed t16 and d12 (CPU)

## L-meta-2082
- PG(2,3) refute of an existence (<= 64 gates with a double re-read property): a statement over all circuits, research-level. Released missing_lemma.

## L-meta-60177
- One-NOT saves nothing, 8 vertices 17 edges: lower-bound certificate infeasible. Released missing_lemma.
- 09:27Z tt_multi got MINMAX=1 (monotone: only min-true/max-false rows). Restarted dual search S=12,13 (dm*.out) and E alone S=11,12 (e*.out). h13 timed out (1200 s) unfinished.

## L-meta-45485
- mono6 refute (table 4276808384*2^32+4008241792): monotone lower-bound certificate above the general size, far over 512 KiB. Released missing_lemma.
- 09:44Z tt_multi accepts LO:HI interval outputs. Dual search with taps relaxed to x0|x4 <= A <= x0|x4|E (same for x1|x4): S=14 not found in 100 s; started S=13,14 (di*.out, 1800 s). Killed dm12. E alone: S=14 SAT in seconds (e14.out), S=12 unfinished 600 s.

## L-meta-59595
- One-NOT saves nothing, 8 vertices 16 edges: lower-bound certificate infeasible. Released missing_lemma.
- e13 SAT (13-gate monotone E, e13.out). By hand: rearranged e13 has wire x0|x4 at 13 gates; x1|x4 costs +1 -> dual 14 + 2 NOT = 16 = incumbent. Argued 2 NOT-type gates are needed (p cannot be NOT(x0x1x4) AND monotone).

## L-meta-107854
- Value unit, 7-input (upper 10): floor certificate is millions of hints (see L-meta-107049). Released missing_lemma.

## L-meta-107891
- Value unit, 7-input (upper 10): floor certificate is millions of hints (see L-meta-107049). Released missing_lemma.
- Hand circuit (16 gates, verified on all 256 inputs, dual of a 14-gate monotone E with wires x0|x4 and x1|x4, then 2 NOTs):
  E gates (op,a,b), inputs 0..7: or0,4 | or2,7 | or8,9 | or5,6 | and10,11 | or6,7 | or0,1 | or14,3 | and13,15 | or14,7 |
  and4,17 | or12,16 | or19,18 | or1,4 ; dual swaps and/or; VC = wire 20, taps NOT(wire 8), NOT(wire 21).

## L-meta-108066
- Value unit, 7-input (upper 10): floor certificate is millions of hints (see L-meta-107049). Released missing_lemma.

## L-meta-93711
- Lower bound: no monotone ladder <= 8 for the XOR graphs of sides 2..4 with cone restrictions; needs a certificate over all circuits with cone conditions (no generator). Released missing_lemma.

## L-meta-9743
- Open: monotone <= 123 for a 42-vertex 104-edge edge function (PG(2,4) incidence minus one edge, star bound 124 = |E|+tau-1); taken at 10:18Z with 17 min left. Released missing_lemma.

## L-meta-42696
- Vertex cover (mask 258987200) + taps xor(x0,x4), xor(x4,x1) on covers, <= 15 (incumbent 16). Hand circuit 16 verified (dual of a 14-gate monotone edge-function circuit with wires x0|x4, x1|x4, plus 2 NOTs). vcpar_sat S=15: cadical 40 min, glucose4 SYM=1 30+ min, unfinished; S=16 sanity unfinished in 7 min. Structured tt_multi searches (general a,b,VC S=13 20 min; dual exact and interval S=13/14 up to 35 min) unfinished. Monotone E alone: 14 SAT in seconds, 13 in 10 min, 12 unfinished 25 min. Details in CALCULATIONS.md. Released out_of_time.

## L-meta-108763
- Value unit, 7-input (upper 10): floor certificate is millions of hints (see L-meta-107049). Released missing_lemma.

## Run summary (10:19Z)
- 0 results. About 45 units taken and released: 2 statement_seems_false (L-meta-90270 exhaustive; L-meta-93714 SAT UNSAT at 8),
  3 out_of_time (L-meta-9753 Heawood <= 26, L-meta-20239 8x8 rep <= 24, L-meta-42696 vertex cover + taps <= 15),
  the rest missing_lemma (lower bounds, 7-input value units, research lemmas).
- New tools: tools/tt_multi.py (multi-output exact synthesis, MINMAX and interval outputs), tools/cegar_circ.py (lazy-row synthesis);
  work/2026-11-30T0800Z/lrat_core.py (LRAT core size), m90270.py.

## L-meta-108750
- Value unit, 7-input (upper 10): floor certificate is millions of hints (see L-meta-107049). Released missing_lemma.

## L-meta-17162
- C4-free two-level replacement step (research family). Released missing_lemma.

## L-meta-47223
- mono6 positive twin (table 4276677320*2^32+3974684672): general lower-bound certificate at m-1 far over 512 KiB (see L-meta-87075). Released missing_lemma.

## L-meta-34818
- One-NOT saves nothing, 8 vertices 14 edges: lower-bound certificate infeasible. Released missing_lemma.

## L-meta-20580
- 32x32 rep (k=5 family), AND/OR/NOT <= 150 gates; checked circuit 180 (NOTES run 7: greedy OR-sharing never below 180). Taken at 10:20Z with 14 min left. Released out_of_time.

## L-meta-18855
- Perfect matching on K6 (15 edge bits), <= 30 AND/OR/NOT gates (desk holds 34: x_0j AND PM4(rest), 5 x 5 + 5 + 4). By hand: grouping by single edge needs 15 disjoint-pair products (each pair completes to one matching), no saving found. Taken 10:21Z, no time for a search plus Lean check before the 10:35Z pause. Released out_of_time.

## L-meta-9838
- Open: <= 113 gates for a C4-free 40-vertex 95-edge edge function (no two vertices share 2 neighbours; star bound is the known 114). Released missing_lemma.

## L-meta-52305
- One-NOT refute, 8 vertices 16 edges: monotone lower-bound certificate infeasible. Released missing_lemma.

## L-meta-59782
- One-NOT refute, 8 vertices 21 edges: monotone lower-bound certificate infeasible. Released missing_lemma.

## L-meta-33605
- Randomized counting algorithm (permanent approximation) on Turing machines: research formalization. Released missing_lemma.

## L-meta-60252
- One-NOT refute, 8 vertices 18 edges: monotone lower-bound certificate infeasible. Released missing_lemma.

## L-meta-42123
- mono6 refute (table 4276808392*2^32+4274579592): monotone lower-bound certificate far over 512 KiB. Released missing_lemma.

## L-meta-33616
- Algorithm/circuit-family statement (signed trace over cyclic parity sensors): research formalization. Released missing_lemma.

## L-meta-7919
- Gate-elimination step (degree-3, girth >= 7, optimal AND/OR/NOT circuits, a degree-2-fan-out vertex): general research proof. Released missing_lemma.

## L-pcx-189
- Res(2) refutation of PHP(4,3) in <= 50 lines (known 63; floor 2*22-1 = 43 since PHP(4,3) has 22 clauses, all needed). Constructive (list of lines checked by decide). Taken 10:24Z, too late to build. Released out_of_time.

## L-meta-107943
- Value unit, 7-input (upper 10): floor certificate is millions of hints (see L-meta-107049). Released missing_lemma.

## L-meta-80622
- Side-six (6x6) AND/OR rep, mask 13009154740, <= 16 (contributor holds 17): tools/rep_auto.sh (promise_sat rep 6 6 MONO=1 S=16, 3 solvers) unfinished in 7 min (10:25-10:32Z), stopped at the pause. Released out_of_time.

## After 10:20Z (continuation, until the 10:35Z pause)
Units L-meta-34818, 20580, 18855, 9838, 52305, 59782, 33605, 60252, 42123, 33616, 7919, L-pcx-189, L-meta-107943, 80622: all
released (entries above). Only searches: L-meta-9838 C4 check (none; star bound), L-meta-80622 rep_auto S=16 unfinished in 7 min.
Final: 0 results this run.
