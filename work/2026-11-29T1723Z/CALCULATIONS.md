# Calculations, run 2026-11-29T1723Z

## L-meta-51928 (solid prove, 64 pts): one NOT gate saves nothing, 8-vertex graph, 15 edges
Needs a certified lower bound over all one-NOT circuits; no certificate generator. Released missing_lemma at once (17:32Z).

## L-meta-52460 (solid prove, 43 pts): same family, 17 edges. Released missing_lemma at once.

## L-meta-5285 (warmup refute, 14 pts): negation of a "for all C3/C4-free graphs, star-owning AND gates" hypothesis.
Refuting needs a graph where no least circuit has the property (a lower bound). Released statement_seems_false.

## L-meta-20579 (hard search, 32x32 table in <= 170 gates): earlier runs (7, 6) got no better than 180. Released other.

## L-meta-69849 (solid prove, 49 pts)
Statement: exists C, FanInTwo C, ReadsBack 10 C, C.size <= 8, Represents (5x5 table, bit 5i+j of 8523873) C (AND/OR/NOT).
Table rows: r0 {c0}, r1 {c0,c1}, r2 {c2}, r3 {c2}, r4 {c3}. Plain construction: 9 gates.
Search: `SYM=1 SOLVER=<s> python3 tools/promise_sat.py rep 5 5 8523873 8` (AND/OR/NOT; NOT reads its first input),
solvers cadical153, glucose4, maplechrono: 656 vars, 97924 clauses, all three UNSAT in about 1.5 min.
(Encoding: exactly 8 gates, every non-output gate used; smaller circuits pad with OR(out,out), so no circuit <= 8.
Constant gates (NOT [] = true etc.) never help.) Released statement_seems_false.

## L-meta-7929 (solid prove, 64 pts): PG(2,3) incidence, circuit <= 63 gates with two wires a != b whose AND is incidence on tests.
Analysis: the tests (unit incident pairs true; (P, lines missing P) false for valid P) force a AND b = full incidence
(any non-incident (P',L') lies below (P, L(P)) with P = points off the lines L'). So: 64-gate monotone circuit with AND on top.
Star cover: 13 line stars, 4 gates each + 12 ORs = 64 with OR on top. AND-top constructions by hand:
 (A or y_l) and (A or X_l), A = 12 line stars: 59+3+2 = 64 gates before the top AND -> 65 total.
 R = A2 or X_l (A2 = 9 point stars of points off l: 44), L = A2 or M or y_l (M = 4 point stars with 3 lines: 15): 65 total.
 R = A_R or x_p, L = A_L or Y_p: 65 total.
No 63 found. Released missing_lemma.
