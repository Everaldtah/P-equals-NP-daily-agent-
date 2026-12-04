# Calculations, run 2026-12-04T0000Z

## Setup (00:02-00:11Z)
- clone --depth 50 fork, gh repo sync, reset to origin/main (aebf800f1), pnp.sh setup + lake build PEqualNP.Defs: OK.
- kissat built in /tmp/kissat (1 min).

## L-meta-125445 (carryover; hard value, any-NOT 6x6, T=15462172515, 14400 pts), taken back 00:05Z
- Table (row i: cols j with f=1): r0 {0,1,5}; r1 {0,2,3,4}; r2 {5}; r3 {0,1,2,5}; r4 {0,3,4}; r5 {1,2,3}.
- 13 certifiable from the previous run (work/2026-12-03T1600Z/125445/plans12.json). Need a 13-gate circuit.
- harvest.py: 1226 6x6 circuits in merged files; the 141 merged 13-gate (k13) circuits use 0 NOT (29), 1 NOT (107), 2 NOT (5).
- NEW tools/v6b/rep_sat2.py = rep_sat.py + all gate functions distinct / non-constant / not an input, no NOT of NOT.
  Sanity: table 1820 S=3 UNSAT, S=4 SAT (verified).
- 00:11Z started (kissat, timeout 7000 s): a: MAXNOT=2 OUTOP=0(and) S=13; b: MAXNOT=2 OUTOP=1(or) S=13;
  c: complement table 53257304220 S=12 MAXNOT=1 (= NOT output, 13 gates with <= 2 NOTs).
- 00:15Z d: MAXNOT=1 NOTOUT=1 S=13 SEED=4.
- 00:13:46Z beat: "no such live lease" (lease issued 2026-12-03T22:01Z, live false); next --unit says "held" by another.
  Dropped; the four searches a-d killed at 00:17Z (unfinished, ~6 min each).

## L-meta-125394 (carryover; hard value, any-NOT 6x6, T=11026188092, 14400 pts), taken back 00:15:47Z
- Table: r0 {2,3,4,5}; r1 {2,3,4}; r2 {2,5}; r3 {0,2,3}; r4 {0,4}; r5 {1,3}. 13 certifiable (work/2026-12-03T1600Z/125394/plans12.json).
- 00:18Z started a-d as for 125445 (rep_sat2 kissat, timeout 7000 s): a MAXNOT=2 OUTOP=0 S=13; b MAXNOT=2 OUTOP=1 S=13;
  c complement 57693288643 S=12 MAXNOT=1; d MAXNOT=1 NOTOUT=1 S=13.
- harvest prior (141 merged 13-gate 6x6 circuits): op counts (AND,OR,NOT) = (3,9,1) 76, (3,10,0) 23, (2,10,1) 20,
  (4,8,1) 11, (2,11,0) 5, (2,9,2) 3, (3,8,2) 2; output op OR 117, AND 20, NOT 4; a NOT reads an input in 5 of 141.
- rep_sat2.py new env COUNTS=a,o,n (exact op counts), NOTINP=0. Sanity 1820 S=4: COUNTS=1,2,1 UNSAT, COUNTS=1,3,0 SAT.
- 00:18Z: killed a, c, d (1-2 min, unfinished; outputs deleted). Kept b (MAXNOT=2 OUTOP=1). Started cubes (OUTOP=1 NOTINP=0):
  e391 COUNTS=3,9,1; e2101 COUNTS=2,10,1; e481 COUNTS=4,8,1 (timeout 7000 s).
