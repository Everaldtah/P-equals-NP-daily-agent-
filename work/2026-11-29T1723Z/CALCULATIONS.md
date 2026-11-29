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

## L-meta-69942 (solid prove, 45 pts): 5x5 table 9637954, AND/OR/NOT <= 8
Rows r0 {c1}, r1 {c1}, r2 {c2}, r3 {c1,c2}, r4 {c0,c3}. `SYM=1 SOLVER=<s> python3 tools/promise_sat.py rep 5 5 9637954 8`:
656 vars, 97924 clauses, UNSAT on all three solvers (cadical153, glucose4, maplechrono) in about 5 min. Released statement_seems_false.

## L-meta-69797 (solid prove, 47 pts): 5x5 table 7507041, AND/OR/NOT <= 6
`SYM=1 python3 tools/promise_sat.py rep 5 5 7507041 6`: 468 vars, 56739 clauses, UNSAT (3 solvers, 10 s). Released statement_seems_false.
(Refute twins need an LRAT certificate checked in-file; merged 4x4 size-3 one, L_meta_61139, is 33 KB: 5x5 at 6-8 gates is out of reach.)

## L-meta-76306 (solid refute, 59 pts): no Monotone2 circuit <= 14 (ReadsBack 12) represents 6x6 table 21231567179 (bit 6i+j)
Rows: r0 {c0,c1,c3}, r1 {c0,c2}, r2 {}, r3 {c5}, r4 {c0,c4,c5}, r5 {c0,c1,c4}.
Search: `MONO=1 SYM=1 SOLVER=<s> python3 tools/promise_sat.py rep 6 6 21231567179 14` (3 solvers) and S=13 (cadical).
Runs (started 17:49Z): cadical153, glucose4, maplechrono at S=14 (all promise points); cadical153 S=13 (killed 17:56);
cadical153 FORBID=2 S=14 (row 2 is empty, so its input can be set to 0 in a monotone circuit) from 17:56;
cadical153 NOCONST=1 FORBID=2 S=14 from 18:18 (NOCONST: no AND of two rows or two columns, constant 0 on the promise).
All unfinished at 18:30Z (41 min). Hand constructions: row stars sharing c0|c1 give 15 gates; mixed products
(R1|C1)&(R2|C2) (cover R1xC2 and R2xC1) give 15-17. Released out_of_time.

## L-meta-18198 (solid prove, 79 pts): PG(2,3) traced-AND structural step, needs minimality of 63-64-gate circuits. Released missing_lemma.

## L-meta-76433 (solid prove, 40 pts): exists Monotone2 C, ReadsBack 12, size <= 16, represents 6x6 table 67951279370
Rows: r0 {c1,c3}, r1 {c2,c4,c5}, r2 {c0,c1,c5}, r3 {c0,c2,c3}, r4 {c1,c4}, r5 all. The rest (r0-r4) is C4-free,
13 edges, vertex cover >= 5, so a plain star cover is 12+5 = 17 for the rest, 18 with OR r5; the desk holds 17.
Runs: `DROPWIRE=5 MONO=1 SYM=1 SOLVER=cadical153 python3 tools/promise_sat.py rep 6 6 67951279370 15` from 18:01Z
(the rest in 15 gates, r5 points don't-care, then OR r5); NOCONST=1 variants with maplechrono and glucose4 from 18:30Z;
full `NOCONST=1 MONO=1 SYM=1 ... 16` (cadical153) from 18:30Z.

## L-meta-42697 (solid refute, 50 pts): no FanInTwo circuit <= 15 gates (inputs x0..x7, false, true) decides vertex cover of
graph 258987200 (edges 04 14 05 25 45 06 16 26 36 46 07 17 37 47 57 67) with wires p = x0 xor x4, q = x4 xor x1 on covers.
New tool tools/vcpar_sat.py (all 256 inputs, operand value variables): `SYM=1 python3 tools/vcpar_sat.py 258987200 0 4 1 15`:
12683 vars, 222206 clauses, from 18:31Z (cadical153).
Result at release (18:49Z): no answer from any run (drop5 S=15 cadical ran 48 min; NOCONST runs 19 min). Released out_of_time.

L-meta-42697 runs: S=15 cadical 18:31-18:59Z unfinished (28 min); S=16 cadical 18:43-18:59Z unfinished; S=18 cadical
5 min unfinished. tools/vcpar_sat.py checked on small cases: graph mask 1 (edge 0-1), marks 0,0,0, S=1: SAT [or 0 1];
marks 2,3,2: S=5 SAT, S=4 UNSAT. Released missing_lemma (a refute needs a lower-bound certificate anyway).

## L-meta-77961, L-meta-78041, L-meta-78578 (value units: exact AND/OR/NOT size of 6-input functions, bounds 8..18-20)
Need a certified lower bound. Released missing_lemma at once.
## L-meta-20579 (re-offered 18:50Z, range "NOT output mask 0c"): the 180 construction's 32 operand unions have 4-7 rows,
so OR_S = NOT OR_(complement) does not help. Released other.
## L-meta-17645 (TopForm junk-AND research step), L-meta-60096 (one-NOT 8-vertex refute): released missing_lemma.
## L-meta-5378 (warmup "It is false that" reduction hypothesis): released statement_seems_false.

## L-meta-64140 (solid prove, 46 pts): Monotone2, ReadsBack 10, size <= 12, 5x5 table 18125922
Rows: r0 {c1}, r1 {c0,c1}, r2 {c0,c2}, r3 {c0,c3}, r4 {c0,c4} (column c0 = rows 1-4, plus a diagonal). Plain 13.
Hand: (c0 | M) & (R | c1) with M = (r0|r1)c1 | r2c2 | r3c3 | r4c4, R = r1|r2|r3|r4: 14; mixed products: 14.
Runs from 18:51Z: tools/rep_auto.sh (cadical153, glucose4, maplechrono, MONO=1 SYM=1 S=12) + NOCONST=1 cadical153.

## L-meta-18683 (hard prove, 193 pts): signature circuit: 11 input signatures (40 bits: rows 0-15 = the 16 edges of a
C4-free 11-vertex graph, rows 16-39 = its 24 maximal independent sets), 21 AND/OR gates, some wire = 65535.
Star cover lower bound for products of two OR groups: 15 + 7 = 22 (R_meta_8610_* comments).
New tool tools/sig_sat.py (checked: 4 points, target 7 = 3|6 -> SAT [or 0 1]).
`SYM=1 SOLVER=<s> python3 tools/sig_sat.py 40 21 65535 <11 inputs>`: 4284 vars, 69171 clauses; cadical153 and maplechrono from 19:02Z.
