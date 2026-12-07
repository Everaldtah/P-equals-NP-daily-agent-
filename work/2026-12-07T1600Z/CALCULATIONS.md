# Calculations, run 2026-12-07T1600Z

## Desk
- 16:07Z `pnp.sh next --unit L-pcx-121` and `pnp.sh next`: "Handing out new steps is paused while the queue of submitted
  proofs is checked and merged" / "no unit right now; ask again in about 1800 seconds".
- Poller: `bash work/2026-12-07T1600Z/poll.sh work/2026-12-07T1600Z "--unit L-pcx-121" ""` (every ~3 min; log poll.log).

## L-pcx-121 (offline, unit not held): Res(⊕) refutation of PHP 4→3 with ≤ 55 lines
- 16:07Z started `python3 tools/php_tpart_lin.py 18` (log pcx121/tlin_18.log) and
  `python3 pcx121/tbp.py 21` (non-symmetric regular T-part, log pcx121/tbp_21.log), as logs/CARRYOVER.md says.
- 16:14Z `python3 pcx121/resxor_rc.py 3 2 18` (resxor_sat.py with forms = singletons + row sums + column sums;
  3888 vars, 50071 clauses) started, killed at 16:15Z after the argument below made it pointless.

### Hand proof: PHP 3→2 has no Res(⊕) refutation with ≤ 18 lines (so its minimum is 19)
1. Only ancestors of ∅ matter (dropping the others leaves a valid refutation). PHP 3→2 is minimally unsat, so
   all 9 axioms are ancestors. Let r = resolutions, w = weakenings among the ancestors.
2. Ancestor DAG: 9 + r + w nodes, 2r + w edges, every node except ∅ has out-degree ≥ 1, so 2r + w ≥ 8 + r + w,
   r ≥ 8; surplus s = r − 8. Lines ≥ 9 + r + w = 17 + s + w.
3. Axioms and resolvents only contain forms of their parents, so a form of support ≠ 1 (parity or ∅) first appears
   in a weakening line, and a resolution step removes only its pivot equations: every other equation of a parent
   survives into the resolvent.
4. ≤ 18 lines ⇒ (s, w) ∈ {(0,0), (1,0), (0,1)}. w = 0: plain resolution, ≤ 18 lines is UNSAT (run 2026-12-07T0700Z,
   support-1 N = 18) — also the known minimum is 10 steps = 19 lines. (s, w) = (0, 1): the ancestor DAG is a tree,
   so the two parents of a resolution have disjoint ancestor sets and at most one descends from the weakening W;
   a pivot of support ≠ 1 needs both parents to contain it, impossible. So all pivots are single variables, the
   support-≠1 equations of W reach ∅ unchanged, hence W has only single-variable equations: then the proof is a
   tree-like resolution refutation with one weakening using each axiom once (8 steps); weakening is removable in
   tree resolution without growing it, giving an 8-step resolution refutation: contradiction with the minimum 10.
   (If W's parent is a tautology, W is a tautology and the same argument applies.)
   ⇒ PHP 3→2: Res(⊕) minimum = resolution minimum = 19 lines. The 18-line searches of earlier runs can stop.
5. Same count for PHP 4→3: lines = 43 + s + w (A = 22), so ≤ 55 needs s + w ≤ 12, and a parity pivot needs both
   parents to descend from weakenings (two weakenings, or one shared weakening = surplus).
- NEW tools/php_tpart_dag.py K: exact SAT, rotation-symmetric GENERAL-DAG (not necessarily regular) plain-resolution
  T-part: 12 axioms over pigeons b,c,d, 3K resolution lines in K orbits of the hole rotation, some line ⊆ T_1.
  K = 8 (24 lines): SAT in 0.6 s (log pcx121/dag_8.log, a 24-line T-part found). K = 7 (21 lines): UNSAT in 4 min 4 s
  (742 vars, 11825 clauses, cadical153; pcx121/dag_7.log). So no orbit-only symmetric T-part reaches 21.
- tools/php_tpart_dag.py K cadical153 fixed:21 (K slots, each an orbit of 3 lines or one rotation-invariant line, total
  ≤ 21 lines): K = 9 (≥ 3 fixed: 6 orbits + 3 fixed) UNSAT ~1 min; K = 11 (5+6) UNSAT ~1 min; K = 13 (4+9) UNSAT 2.4 s;
  K = 15, 17, 19, 21 UNSAT < 1 s each (logs pcx121/dagf_K.log). With K = 7 (orbit-only) UNSAT above:
  ⇒ NO rotation-symmetric plain-resolution T-part (general DAG, any mix of orbits and invariant lines) has ≤ 21 lines.
  (Non-symmetric `php_tpart_dag.py 24 cadical153 nosym` did not even find the known 24-line one in 300 s.)
- NEW tools/php_full_sym.py n K T B: whole PHP n→3 plain-resolution refutation = K symmetric slots + free tail of
  T lines, ≤ B derived lines. Sanity run `php_full_sym.py 4 11 3 36` (should be SAT: 58-line layout) started 16:39Z.
- `php_full_sym.py 4 11 3 36` (sanity, known SAT): no answer in 15 min (timeout 900) — too slow. `php_full_sym.py 4 10 3 33`
  (the ≤ 55 question for symmetric body + 3-line tail) started 16:49Z.
- tools/php_tpart_dag.py with env UNIT=1: all 22 axioms, symmetric slots, target a line ⊆ {¬a1} (then P_a + ¬a1,¬a2,¬a3
  = 3 tail lines). `UNIT=1 php_tpart_dag.py 11` (33 lines, known SAT via the 58-line proof): no answer in 500 s.
  `UNIT=1 php_tpart_dag.py 10` (30 lines: would give 22 + 30 + 3 = 55) started 17:07Z.
- 17:28Z killed `php_tpart_lin.py 18` after 80 CPU-min with no output (unfinished, as in earlier runs).
- php_tpart_dag.py env USEFUL=1 adds "every non-final orbit and every axiom orbit is a parent of some later line":
  T-part K = 8 SAT 1.2 s, K = 7 UNSAT 53 s (agrees). `UNIT=1 USEFUL=1 php_tpart_dag.py 10` started 17:28Z (unitU_10.log).
- 18:26Z all searches stopped, all UNFINISHED: `tbp.py 21` (non-symmetric regular T-part, 136 CPU-min, no output),
  `php_full_sym.py 4 10 3 33` (95 CPU-min), `UNIT=1 php_tpart_dag.py 10` (77 CPU-min), `UNIT=1 USEFUL=1 php_tpart_dag.py 10`
  (57 CPU-min). No answer either way for a symmetric 30-line derivation of ¬a1.

## Desk summary
- 16:07Z-18:25Z: 45 poll rounds (poll.log), every answer "paused while the queue of submitted proofs is checked and merged" or
  "no unit right now; ask again in about 1800 seconds". No lease held, nothing submitted or released. 0 results.
- 18:26Z final `pnp.sh next`: still paused.
- 18:26-18:34Z four more `pnp.sh next` polls (18:26:46, 18:29:21, 18:31:52, 18:34:23): still paused / no unit. Pause point reached holding no unit.
