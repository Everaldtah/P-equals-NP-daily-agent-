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
plus one weakening; 18 lines needs plain resolution ≤ 17 + ... i.e. impossible since plain resolution needs 19.
Hence Res(⊕) minimum for PHP 3→2 = 19 lines (same as resolution).
Plain resolution ≤ 55 for 4→3 (33 resolution steps) would settle the unit (resolution is a special case: singleton forms).
Search: pcx121/robp.py m n N = CEGAR SAT for a read-once branching program (= regular resolution) with N internal nodes
(lines = N + 22), points start at the critical assignments, counterexamples added 20 per round; cadical153.
- `python3 robp.py 3 2 10`: FOUND in 1 iteration (0 s). `python3 robp.py 3 2 9`: UNSAT (24 s). (matches minimum 10 steps.)
