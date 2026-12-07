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
