# Calculations, run 2026-11-29T1042Z

## L-meta-59396 (hard refute, 203 points)
Statement: NOT (for every AND/OR/NOT fan-in<=2 circuit with at most one NOT gate computing the edge
function f_G(x) = OR_{ij in E} x_i x_j on 8 vertices, there is an AND/OR circuit with at most as many gates).
E = 0-2 0-3 1-3 1-4 2-4 0-5 1-5 2-5 3-5 0-6 1-6 3-6 4-6 0-7 2-7 3-7 4-7 6-7 (18 edges).
So a proof needs: a one-NOT circuit with s gates + a certified lower bound "every monotone circuit has > s gates".

### By hand
- Adjacency: 0:{2,3,5,6,7} 1:{3,4,5,6} 2:{0,4,5,7} 3:{0,1,5,6,7} 4:{1,2,6,7} 5:{0,1,2,3} 6:{0,1,3,4,7} 7:{0,2,3,4,6}.
- Complement H (10 edges): 0-1 1-2 2-3 3-4 4-0 (a 5-cycle) + 4-5 5-6 5-7 2-6 1-7. H is triangle-free
  (checked each pair of H-edges at a common vertex), so alpha(G) = 2, min vertex cover of G = 6.
- Since H is triangle-free: f = T3(x) OR (T2(x) AND NOT H(x)), with T_k = threshold-k and H(x) = OR of H-edges.
  One NOT gate. T2/T3 on 8 inputs plus H cost well over 20 gates, so this is not a shortcut.

### Biclique-cover upper bound (monotone)
Command: python3 biclique_ub.py "<E>" (DFS over biclique covers; cost sum(|A|+|B|-1) + (k-1)), 5 min, best 18:
(2,3)x(0,5,7), (0,1)x(3,5,6), (0,6)x(3,7), (4)x(1,2,6,7)  -> 18 gates monotone.

### Exact SAT runs (tools/ao2_exact.py, GRAPH=1, all 256 inputs, pysat default solver)
- GRAPH=1 timeout 900 python3 tools/ao2_exact.py 8 0 "<E>" 15   (monotone): unfinished at 15 min (no output).
- GRAPH=1 timeout 900 python3 tools/ao2_exact.py 8 0 "<E>" 17   (monotone): unfinished at 15 min.
- GRAPH=1 NOT=1 timeout 900 python3 tools/ao2_exact.py 8 0 "<E>" 15 (one NOT): unfinished at 15 min.
Lean: nothing built. Released 11:07Z as missing_lemma (needs a monotone lower-bound certificate at s ~ 15-18
on 8 vertices; the merged sibling L-meta-59399 is a 474 KB custom certificate).

## L-meta-11094 (hard prove, 230 points)
Statement: ∃ x1, ∀ n (G : SimpleGraph (Fin n)) C, G has an edge → IsLeastAO G C → TopForm G C →
(junk G C).Nonempty → |E| + |E| ≤ C.size + 1 + x1 * sqrt(n+1).
(junk = AND gates not below F; TopForm = no below-F AND strictly inside the cone of an AND; IsLeastAO =
least size among fan-in-exactly-2 AND/OR circuits with no constants.)
Note: no NoFourCycle hypothesis here.

### Small cases by exhaustive enumeration (junk_small.py n MAXS: all least circuits, no dead gates,
output = last gate, no repeated wire values)
n = 4, MAXS = 6 (all 11 graphs with an edge; K4 needs > 6): no least circuit is TopForm with junk
(so the hypothesis is never met). Least sizes and 2|E|-S-1:
 K2:1,0 | 2K2:3,0 | P3:2,1 | K1,3:3,2 | P4:4,1 | K3:4,1 | paw:5,2 | C4:3,4 | K4-e:5,4.
- n = 5, MAXS = 7, 14 min limit: 13 graphs finished (up to 4 edges), none has a least TopForm circuit with junk.
Released 11:25Z missing_lemma.

## L-meta-42699 (solid refute): released out_of_time with no calculation (taken 11:25Z). Graph of mask 134067336:
16 edges (0,3) (1,4) (0,5) (2,5) (3,5) (0,6) (1,6) (3,6) (4,6) (5,6) (0,7) (1,7) (2,7) (3,7) (4,7) (5,7).

## L-meta-63187 (refute) / L-meta-63186 (prove): 5x5 table 12950660, Monotone2, <= 10 gates
Table rows: r0 ..1.. | r1 ..1.. | r2 111.. | r3 11.1. | r4 ..11.
Hand: (r2|r3)&(c0|c1) [3] + (r0|r1|r2|r4)&c2 [4] + (r3|r4)&c3 [2] + 2 ORs = 11.
MONO=1 SYM=1 timeout 420 python3 tools/promise_sat.py rep 5 5 12950660 10 -> 860 vars, 154275 clauses, SAT in ~10 s:
[('or',3,7),('or',5,6),('or',4,11),('or',0,12),('or',2,8),('or',13,14),('or',1,15),('and',12,14),('or',10,17),('and',16,18)]
verified True. (wires 0-4 rows, 5-9 columns.) Refute released statement_seems_false.
Lean: tools/emit_lean.py L_meta_63186 skel "<gates>" 10 -> L_meta_63186.lean; tools/pnp.sh check: pass (13 s). PR 67380.

## L-meta-18023 (hard prove, 264 pts): for C4-free bipartite R, every IsAO2 circuit for f_R has a biclique cover
with sum(|A|+|B|) <= size + 1. Taken 11:28Z, released out_of_time at 11:29Z with no calculation.

## L-meta-63545 (refute) / L-meta-63544 (prove): 5x5 table 16030950, Monotone2, <= 12 gates
Table rows: r0 .11.. | r1 111.. | r2 111.. | r3 1..1. | r4 1111.
MONO=1 SYM=1 timeout 300 python3 tools/promise_sat.py rep 5 5 16030950 12 -> 1080 vars, 228190 clauses, SAT in ~20 s:
[('or',1,2),('or',6,7),('and',4,11),('or',8,10),('or',12,13),('or',0,14),('or',3,4),('and',5,14),('or',5,15),('or',11,17),('or',16,19),('and',18,20)]
verified True. Refute released statement_seems_false. Lean: emit_lean.py L_meta_63544 skel "<gates>" 10; check pass. PR 67434.
