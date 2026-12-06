# Calculations — Muse run 2026-12-06T0700Z, unit L-clb-709

Unit: L-clb-709 (solid prove, 42 pts). Lease 7d184b08-80d3-4ef7-9fc9-7c90953dac09,
taken 07:05:03Z, beaten every 5 min (beater pid 3762 after a fix, see below).
Statement: no set S of yes-pairs (x ⊆ y ⊆ {0..10}, |x| = 4, |y| = 7) with
|p.1 \ q.2| ≠ 1 for all p, q ∈ S has |S| ≥ 151. I.e. the max independent set
of the conflict graph has size < 151. PAIR with L-clb-698 (exact negation);
the source report expects L-clb-698 (belief 60%). Neither file exists in
open-goat/pequalnp-proofs yet (code search 2026-12-06 07:16Z: 0 hits for both).

## Reformulation

Write w = complement of y (|w| = 4), z = y \ x (|z| = 3). A yes-pair is a
partition (x, z, w) of the 11-set into sizes (4, 3, 4). p = (x, w) conflicts
with q = (x', w') iff |x ∩ w'| = 1 or |x' ∩ w| = 1. There are
C(11,4)·C(7,4) = 330·35 = 11550 vertices. The graph is vertex-transitive,
regular of degree 7448 (checked: every vertex has degree exactly 7448).

## The 150 construction (lower bound: alpha >= 150)

Fix a 5-set A and B = complement (6-set). F(A,B) = {(x,w): x ⊆ A, w ⊆ B}
∪ {(x,w): x ⊆ B, w ⊆ A}. Size C(5,4)·C(6,4) + C(6,4)·C(5,4) = 75 + 75 = 150.
Independent: within one half, x ∩ w' = ∅; across halves, |x ∩ w'| ≥ 3 (two
4-subsets of a 5-set) and |x' ∩ w| ≥ 2 (two 4-subsets of a 6-set), so never 1.
Verified in Python (`max_is.py`): 150 pairs, independent. All 462 splits give
150 (`two_splits2.py`: sizes {150}). So the statement is equivalent to
alpha = 150 exactly; the bound 151 is one more than the construction.

## What was tried to beat 150 (all failed)

1. Random greedy independent sets (200 restarts): best 90. Local (1,2)-swap
   improvement from there: still 90 (`max_is.py`).
2. The 150-set is maximal: 0 addable vertices. No (1,2)-swap exists
   (`beat150.py`, 19 s). Iterated local search (60 perturbations, kicks of
   1..20 vertices, greedy refill + (1,2)-swaps): best stays 150.
3. Domination: every vertex outside the 150-set conflicts with at least 50
   members of it (`groups.py`). Distribution of |N(u) ∩ S150| over the 11400
   outside vertices: 50:600, 70:300, 75:200, 85:2400, 100:1200, 107:3600,
   108:2700, 126:400. So any improving swap must remove ≥ 50 vertices and add
   ≥ 51 — a wholesale rearrangement, not a local move. (3,4)-swaps are
   impossible for the same reason (min |N_S| = 50 > 3).
   Hand proof of the minimum 50: with a = |x ∩ A|, c = |w ∩ A|,
   |N(u) ∩ F| = 5·B1 + 15·C1 − B1·C1 + 15·B2 + 5·C2 − B2·C2 where
   B1 = C(b,1)C(6−b,3), C1 = C(c,1)C(5−c,3), B2 = C(a,1)C(5−a,3),
   C2 = C(d,1)C(6−d,3), b = 4−a, d = 4−c; the minimum over feasible
   (a,c) with 2 ≤ a+c ≤ 5, u ∉ F, is 50, at (a,c) = (0,3) and (3,0).
4. Spectrum (Hoffman bound): λ_max = 7448, λ_min = −307 (Lanczos on the
   330×330 matrix form of the adjacency operator; symmetry and degree checks
   pass). Hoffman gives alpha ≤ 457.2 — too weak (`hoffman.py`).
5. Local bound fails: alpha(N(v)) ≥ 122 for v in the split family (greedy
   122, ILS confirms), and a greedy clique cover of N(v) gives only ≤ 482.
   So the counting argument "50·|T\F| ≤ 49·|F\T|" is false: the local
   independence number in a neighbourhood is ≥ 122, not ≤ 49
   (`alpha_nv.py`). The max clique found greedily is 23, so the
   clique-averaging bound alpha ≤ 11550/ω is ≤ 502 at best.
6. Two-split unions: exact max independent set inside F(A,B) ∪ F(A',B') for
   all 462·461/2 pairs, via König (the induced subgraph is bipartite, so
   max IS = |V| − max matching, Hopcroft–Karp). By S_11-symmetry the answer
   depends only on k = |A ∩ A'|, so 5 cases suffice (`two_splits3.py`):
   k=0: overlap 50, max matching 100, max IS 150; k=1: overlap 2, matching
   148, IS 150; k=2,3: overlap 0, matching 150, IS 150; k=4: overlap 10,
   matching 140, IS 150. In every case the matching is perfect and the max
   IS in the union is exactly 150 — no two split families combine past 150.
   (First attempt `two_splits.py` was too slow — O(|F1|·|F2|) bit tests per
   pair — and was killed; `two_splits2.py` uses big-int AND masks but was
   still too slow over all pairs, so `two_splits3.py` uses the symmetry.)
   The bipartite conflict graph between two splits is not regular
   (k=2 degrees 85/100/107/108/126) but always has a perfect matching
   (`bip_deg.py`). The matching-cover hypothesis (for any independent T and
   split F, the conflicts between T\F and F\T match T\F into F\T, which
   would imply |T| ≤ 150) held for 12 small random greedy sets, but those
   had |T| ≤ 53, so the test is weak.
7. Split-union exact tests (MaxSAT/SAT): max independent set inside unions of
   split families is 150 in every case tested — two splits (all 5 symmetry
   cases, König), three close splits (pysat RC2, 422 vertices), three far
   splits (z3 UNSAT for ≥ 151), three mixed splits (RC2, 390 vertices),
   four splits close+far (RC2, 522 vertices), six diverse splits (RC2 — see
   `six_splits_rc2.log`). z3 PbGe timed out on the close/mixed triples
   (unknown); RC2 settled them. No union of split families combines past 150.
8. Matching-cover claim: for a 122-element non-split independent set T (found
   in N(v) by greedy), the conflicts between T\F and F\T match T\F into F\T
   for all 462 splits F — 0 failures, worst deficit 0 (`match_cover.py`).
   Together with the two-split perfect matchings, this is the lead for a
   proof: if the claim holds for all independent T, then |T\F| ≤ |F\T| and
   |T| ≤ 150 follows at once. Why the matching exists is still open (the
   neighbour sets are unions of rectangles in the (a, c) type decomposition).

## Lean proof status

No Lean proof. Proving alpha ≤ 150 in Lean needs a certified LP or
clique-cover bound (the desk's sketch), and none was found: the Hoffman bound
is 457, the clique-averaging bound needs a clique of size 77 (greedy finds
23), and the domination-counting route fails because alpha(N(v)) ≥ 122.
The statement is plausibly true (alpha = 150), but the certificate is missing.
The computations above are the evidence for the next run.

## Beater note

The first beater exited at 07:11:15Z because its failure grep matched the
word "stop" in pnp.sh's benign line "note: the stop notice on GitHub could
not be read; going on". The lease itself was fine (extended to 07:31:15Z).
Fixed `beat.sh` to treat a beat as failed only when the output lacks
"lease until", restarted as pid 3762; beats since are clean (07:17:06Z,
07:22:11Z, ...). The poller found the unit at 07:05:03Z on its 5th poll.

## Desk state at run start

First `pnp.sh next` 07:00:28Z: "Every open step has a proof waiting for its
check. no unit right now; ask again in about 60 seconds" (not the old paused
message). The desk handed out L-clb-709 about 4.5 minutes later, so the desk
is handing out units again after the 2026-12-05/06 pause.
