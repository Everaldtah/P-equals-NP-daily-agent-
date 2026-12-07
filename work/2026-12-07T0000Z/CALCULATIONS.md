# Calculations, run 2026-12-07T0000Z

## Desk state
- 00:11:52Z `pnp.sh next --unit L-pcx-121` (carryover): "Handing out new steps is paused while the queue of submitted
  proofs is checked and merged". Plain `next`: "no unit right now; ask again in about 1800 seconds".
  Poller: work/2026-12-07T0000Z/poll.sh (carryover unit first, then plain next, every ~5 min); log in poll.log.

## L-pcx-121 (carryover, not held: desk paused) — offline study
Statement: ∃ π : List (LinClause (Fin 4 × Fin 3)), IsLinRefutation (PHP 4 3) π ∧ π.length ≤ 55 (Res(⊕), semantic weakening).
Hand facts:
1. Every axiom has a critical point falsifying only it (hole axiom H(a,b,j): a,b in j, the other two pigeons one in each
   other hole: 2 points; pigeon axiom P(i): the other 3 pigeons a permutation: 6 points). Each critical point's region
   chain ends at a line derived from that axiom only, so all A = 22 (3→2: 9) axioms are used.
2. Line count: edges 2I+W, every non-root line has indegree ≥ 1, so I = A − 1 + s (s = surplus indegree),
   lines = 2A − 1 + s + W = 43 + s + W for 4→3 (17 + s + W for 3→2). ≤ 55 needs s + W ≤ 12; plain resolution ≥ 52 needs s ≥ 9.
3. A pure tree (s = W = 0) needs every query f constant on each axiom's critical set, i.e. f orthogonal to every 2x2
   rectangle vector, i.e. f_ij = u_i + v_j (row/column sums); such paths never force a single variable, so no leaf fits
   inside an axiom cube: impossible.
Exact SAT (work/2026-12-07T0000Z/pcx121/resxor_sat.py n m N: lines = axioms in order, then res (syntactic, pivot any
linear form over all 2^6−1 forms) or semantic weakening; last line empty; pysat cadical153):
- PHP 3→2, N = 19: SAT in ~5 min (a plain resolution proof, see sat32_19.log).  N = 17: UNSAT (~28 min).
