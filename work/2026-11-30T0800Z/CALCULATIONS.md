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
