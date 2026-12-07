# Calculations, run 2026-12-07T0800Z

## Setup and desk state
- 08:02-08:07Z: clone --depth 50 of the fork (3.3 min), reset to upstream/main (4db4bf951), pnp.sh setup (cache), lake build PEqualNP.Defs.
- 08:07:21Z `pnp.sh next --unit L-pcx-121` (carryover): "not leased: Handing out new steps is paused while the queue of
  submitted proofs is checked and merged". Plain `next`: "no unit right now; ask again in about 1800 seconds".
  Poller: poll.sh (carryover unit, then plain next, every ~3 min); log in poll.log.

## L-pcx-121 (carryover, not held: desk paused) — offline
Statement: ∃ π : List (LinClause (Fin 4 × Fin 3)), IsLinRefutation (PHP 4 3) π ∧ π.length ≤ 55.
Hand fact (3→2): an 18-line Res(⊕) refutation of PHP 3→2 would have 9 axioms, R + W = 9, R ≥ 8 (all 9 axioms used), so
R = 8, W = 1 and every line is used exactly once (tree). Axioms hold only one-variable forms and a resolvent inherits its
forms, so a parity form can only enter through the single weakening and can never be resolved away (the other premise of
any step above it lies in a weakening-free branch with one-variable forms only). So such a proof is a plain resolution tree
plus one weakening that ends with one-variable forms only, i.e. a plain resolution proof of 18 lines: impossible (plain
resolution needs 19).
Hence Res(⊕) minimum for PHP 3→2 = 19 lines (same as resolution).
Plain resolution ≤ 55 for 4→3 (33 resolution steps) would settle the unit (resolution is a special case: singleton forms).
Search: pcx121/robp.py m n N = CEGAR SAT for a read-once branching program (= regular resolution) with N internal nodes
(lines = N + 22), points start at the critical assignments, counterexamples added 20 per round; cadical153.
- `python3 robp.py 3 2 10`: FOUND in 1 iteration (0 s). `python3 robp.py 3 2 9`: UNSAT (24 s). (matches minimum 10 steps.)
- 08:12Z started `python3 robp.py 4 3 36`, `... 33`, (08:18Z) `... 42`: first CEGAR iteration (60 critical points)
  unanswered after 25-30 min each (42 killed 08:43Z unanswered: the encoding is too weak even where solutions exist).
Structure of merged L_pcx_141 (58 lines, plain resolution, no weakening; parsed by pcx121/parse141.py):
  22 axioms; steps 22-45 (24 steps) derive T_k = b_k ∨ c_k ∨ d_k (k = 1,2,3); steps 46-54 (9) derive ¬a_k from T_k and
  the three hole-k axioms of a; steps 55-57 (3) resolve Pa. As a branching program: a-part 12 nodes (tight: 13 leaves
  T_1..3, 9 a-hole axioms, Pa, each used once), T-part 24 nodes = per T_k 2 d-queries + 4 hole checks against d, and
  the three K-states {b,c ∉ two holes} of 2 nodes each, each shared by two T's. s = 15 = Pb+2, Pc+2, Pd+2,
  H(b,d,·)+3, H(c,d,·)+3, K-states+3. So 55 lines in this layout ⇔ the T-part in ≤ 21 lines (resolutions + weakenings).
- tpart.py L (exact SAT, Peitl-Szeider-style line encoding of the T-part, 9 variables, 12 axioms): L = 24 (known SAT)
  unanswered in 10 min (timeout 600): too weak.
- tbp.py N (read-once BP with 3 roots = T-states over the 9 b,c,d variables, all 192 (point, root) pairs, root T_1 queries
  d2 by symmetry): N = 24 unanswered in 5 min without the symmetry clause; N = 21 and 24 restarted 08:43Z with it.
- tbp_sa.c / tsym_sa.c (simulated annealing over BPs, 5-300M iterations): never reached cost 0 even at N = 24/30
  (best 3-10 failing points): SA is useless here.
- tsym.py N = tbp.py restricted to hole-rotation-invariant BPs (N/3 orbits; roots T_1,T_2,T_3 form orbit 0):
  `python3 tsym.py 24`: SAT in 5 s (8 orbits; the L_pcx_141 layout: root d_{k+1}?, d_{k+2}?, 4 hole checks vs d, 3
  K-states of 2 nodes). `python3 tsym.py 21` (7 orbits): unanswered in 10 min (timeout 600); restarted 08:58Z in the
  background (tsym_21.log).
- 08:59Z killed robp.py 4 3 36 (41 CPU-min, no answer) and tbp.py 24 (16 CPU-min, no answer).
- `python3 tsym.py 21` (cadical153): **UNSAT in 322 s**. So no hole-rotation-invariant regular (read-once) T-part with
  21 nodes; with the 12-node a-part, a rotation-invariant regular resolution proof of PHP 4→3 in this layout has ≥ 58 lines.
  (Root query d2 is WLOG: pigeon permutations commute with the rotation; the 2↔3 reflection normalises it.)
- tlin.py N = tsym.py with linear-form queries (pool: 9 singletons, 9 row pairs, 9 column pairs, 3 row triples, 3 column
  triples) and only point-wise correctness: N = 21 SAT in 25 s, but the program merges T_1∧d3=1 with T_2∧d1=0 (node n5)
  and then reaches Pd on d1+d3=0, where d2 is free on the T_1 side: NOT a Res(⊕) proof. Point-wise correctness is too weak.
  Correct condition (every Res(⊕) DAG gives it): falsifying subspaces S_v with S_v ∩ {f_v = b} ⊆ S_child; the least
  choice is S_child = aff(∪ over parents of S_p ∩ {f_p = b}); sinks need S ⊆ the axiom's falsifying cube.
- tlin2.py N = tlin.py with points shared across roots (512 points × nodes) and lazy affine-closure clauses
  (∧ r[w][u] over a small generating set W → r[x][u], for every node u) until the least labels pass: a lower-bound model
  for the number of resolution lines in a rotation-invariant Res(⊕) T-part (weakening lines not counted).
  Started for N = 21 at 09:18Z (iteration 1: 47 s, 924 closure points added).
- tlin2.py first version stopped only when no closure point was new (bug: a valid program was never reported); fixed at
  09:32Z to stop when the least closed labels give no sink violation, and restarted for N = 21 and 18.
- Final state at 10:28Z (all killed then, unanswered):
  - `python3 tlin2.py 21` (cadical153): iterations 1-4 at 53 s / 261 s / 312 s / 332 s, sink violations 576 / 336 / 144 / 240;
    iteration 5 unanswered after 55 CPU-min.
  - `python3 tlin2.py 18`: iteration 1 unanswered after 55 CPU-min.
  - `python3 tlin.py 18` (point-wise model, a relaxation): unanswered after 82 CPU-min.
  - `python3 tbp.py 21` (non-symmetric regular T-part, root T_1 queries d2): unanswered after 99 CPU-min.
  - `python3 robp.py 4 3 33` (whole proof as a read-once BP): first iteration unanswered after 61 CPU-min (killed 09:19Z).
- Desk: 62+ polls 08:07-10:27Z, all "paused" / "no unit right now". No lease held this run. 0 results.
- Extra polls after the stop: 10:29:18Z (carryover + plain next) and 10:33:07Z (plain next): still paused / no unit. Run ends at the 10:35Z pause with 0 results, no lease held.
