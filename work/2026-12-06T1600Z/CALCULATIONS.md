# Calculations, run 2026-12-06T1600Z

## L-clb-804 (solid prove, 84 pts)
Statement: some T : Fin 6 → Finset (Fin 18), all |T b| = 3, with an exact cover, and a de Morgan formula φ on the
12 inputs y(b,j) = x(finProdFinEquiv (b,j)) that equals F_T(x) = ∃ exact cover s, ∀ b, y(b, s b) on every x of
weight 6..8, with φ.leaves < ψ.leaves.length for every NOT-free formula ψ that equals F_T on that band.

Hand facts:
1. All exact covers of U = ⋃ T b select |U|/3 triples, so the cover set C lies on one slice of {0,1}^6;
   F_T = OR_{s∈C} AND_b y(b, s b).
2. Band count: C(12,6)+C(12,7)+C(12,8) = 924+792+495 = 2211 points.
3. Call v relevant if some two band points differing only in v get different F_T values (they are a band edge).
   Any formula (DM or monotone) equal to F_T on the band has a leaf on every relevant v; if v is not relevant,
   F_T on the band is a function of the other 11 inputs. So both sizes are >= R = #relevant.
4. A read-once DM formula with a negated leaf v is antitone in v; F_T is monotone, so F_T is constant on every
   band edge in v, i.e. v is not relevant. Hence a DM formula with exactly R leaves is read-once monotone:
   no separation at size R. A separation needs DM size >= R+1 and a certified monotone bound >= R+2.
5. Single cover: R = 6, AND of 6. Two covers at distance d: read-once monotone, 6+d leaves. R = 7 impossible.
6. Fixing p pairs always selected leaves k = 6-p varying pairs; the varying part is seen on weights
   [max(0,2k-6), k+2] of its 2k inputs (k=3: all but the top point; k=4: 2..6; k=5: 4..7; k=6: 6..8).
No search run: exact DM/monotone formula sizes for 12-input band tables at sizes >= 9 leaves are beyond a
bottom-up enumeration here, and the Lean side would need a monotone lower bound certificate over all formulas.
Outcome: released missing_lemma (needs a monotone formula lower bound method on the band).

## L-clb-465 (open prove, 498 pts; PAIR L-clb-466)
Statement: L-clb-246's few-NOT clique floor (q/(16 k l^4 (log2 q+1)^2))^l ≤ size + T + 3 for any fan-in-2 circuit C with
≤ T NOTs that accepts every graph on q^d vertices with a k-clique and rejects every (k-1)-colourable graph.
Replay check of the merged chain 246 ← 234, 238 (← 241, 239), 237:
- 237 already needs only the sandwich (246 feeds it via coloring_excludes_clique).
- 241's monotonicity hypothesis `_hPm` is unused; its core `main` takes any predicate P with
  hyes: x ≥ h0, P x → C x = true and hno: h0 ≤ x ≤ F b, ¬P x → C x = false.
- With P = Clique k: hyes holds by the sandwich, but hno needs C to reject every k-clique-free x below the union of
  the first L blocks. The blocks are lines of AG(d,q) (K_q cliques) and the bound is only non-trivial when q > k,
  so that union is not (k-1)-colourable: the sandwich does not give hno.
- With P x := (C x = true): main runs, gives h with C h = false (so h is k-clique-free), but the final no-direction
  then needs C to reject h ∪ embed(y) for (k-s)-colourable y; h need not be (k-1)-colourable. Fails.
- Context: Tardos' function is a monotone sandwich in P, so 465 vs 466 asks whether T ≈ log L < log2(#inputs)
  NOTs suffice for a poly circuit of a sandwich function (Fischer needs log2(n+1) NOTs): research-level.
Outcome: released missing_lemma (needs a few-NOT restriction lemma that uses only the sandwich).

## L-lib-2982 (solid prove, 58 pts) — PROVED, PR https://github.com/open-goat/pequalnp-proofs/pull/218688
Statement: for m ≥ 6, t ≥ 1, H F edge sets of K_m: an adaptive policy of q single-edge probes from H (answer: does
the probe touch p) plus a menu of t bans V → Fin 3 per transcript, where some ban "fits" p, exists iff
∃ Q ⊆ H, |Q| ≤ q, s ≤ t, |D| ≤ 2s, code : V → Fin 2^(t-s) separating every p ∈ F that avoids D ∪ V(Q).
Hand analysis:
- fits(ban,p) ⇔ ∃ distinct α β γ, ban p1 ≠ α, ban p2 ≠ β, ban z ≠ γ off p (m ≥ 3: off-p vertices are one colour).
- Classes B_c = ban⁻¹(c). Each ban's fit set is inside ≤ 2 stars or inside one cut:
  empty class + a class of size ≤ 2 → D = that class; empty class, others ≥ 3 → cut (ban z = a);
  no empty class → reps of classes of size ≤ 2 (≤ 2 of them), or (2,2,2) at m = 6 → cut "z is its class rep".
- ⇒: Q = probes on the all-"no" path (ask i ∅), its leaf menu: star bans give D, cut bans give the code bits.
- ⇐: probe Q in a fixed order; on a "yes" at edge e use ban (e1↦0, e2↦1, rest 2) (a star pair);
  on all-"no": ban j < s = star pair of D-elements 2j, 2j+1; ban s+k = cut by bit k of code.
Lean: work/2026-12-06T1600Z/2982/c.lean (465 lines), lake env lean clean in 7 s; pnp.sh check passed (12 s).

## L-clb-866 (solid prove, 44 pts) — PROVED, PR https://github.com/open-goat/pequalnp-proofs/pull/218725
Statement: b,c ≥ 1, n ≥ 2+b·2^(c+1)+u; a threshold (free top weights) of s threshold gates with Σ|w| ≤ W computing
(b+2+u)-clique on n vertices ⇒ 2^(bc) ≤ (s(W+1)+1)^2.
Proof: N0 = 2+b·2^(c+1). Merged L_clb_833 gives e x y (graph on N0 vertices; each edge bit depends on x only or on
y only) with (b+2)-clique ⇔ IP(x,y) odd. Pad: edge index r(j)+i (r(j) = j(j-1)/2) is < r(N0) iff j < N0, so the padded
graph is g(p) = e-bit for p < r(N0), true for r(N0) ≤ p < r(N0+u) (u universal vertices), false after (isolated).
Lemma pad: (k+u)-clique in g on n ≥ N0+u vertices ⇔ k-clique in e (k ≥ 2: an isolated vertex has no neighbour;
at most u clique vertices are universal). Each bottom sum = A_l(x) + B_l(y) (split edges by "depends on x");
A_l(x) ∈ [Lo, Lo+W] so ≤ W+1 values (Int.card_Icc). Forster/sign-rank (signrank_ip, merged as L023) with
n := bc, m := s, V := W+1.
Imports: the checker allows only Mathlib + PEqualNP.Defs, so Helpers/Lindsey, Helpers/SignRank and L_clb_833
were inlined (namespaces SR, E833 inside namespace PEqualNP.Outside.L_clb_866), 74 KB. pnp.sh check passed (24 s).

## L-clb-689 (open prove, 117 pts; PAIR L-clb-700) — released missing_lemma
Statement: ∃ C, for every band-monotone f on levels l..l+g (g ≥ 1) with a depth-D formula (heap-indexed tree) equal to f
on the band, a protocol of depth ≤ D + C(g + log2 n) finds the unique element of x \ y when |x| = l, |y| = l+g,
f x, ¬f y, |x \ y| = 1.
Hand analysis:
- KW walk (Bob picks a false child at AND, Alice a true child at OR) reaches a leaf with val x = 1, val y = 0 in D bits:
  positive leaf → lit ∈ x \ y = {a} (done); negative leaf → lit = z ∈ y \ x (wrong side).
- Restarting on (x ∪ {z}, y) keeps the invariant (band-monotone, size l+1 ≤ l+g) but costs D per restart, up to g+1
  restarts: (g+1)·D, not D + C(g + log n).
- No fixed monotone h_z separates all l-sets without z from all (l+g)-sets with z that form valid pairs
  (some valid x2 ⊆ y1 \ {z}), so a negative leaf cannot be finished by a z-dependent monotone KW game alone.
- Without f, finding a needs about log C(n,l) bits (rectangle count), so the formula must be used in the finish.
- Negation L-clb-700 would need a communication lower bound in Lean: not feasible here.

## L-lib-3367 (solid prove, 67 pts) — released missing_lemma
Statement: q classes (class 0 of size m+r, others m), graph G proper for z with exactly price edges and every
non-relabelling colouring having ≥ 2 monochromatic edges; min over such G of #(2-edge sets whose deletion admits a
wrong colouring) = answer.
Hand structure: each H_ij must be 2-edge-connected spanning (a component swap or a bridge swap gives ≤ 1 mono edge),
so ≥ 2m edges for i,j ≠ 0 and ≥ 2(m+r) for (0,j) (class-0 degrees ≥ 2); price is the sum, so all are tight:
H_ij = Hamiltonian cycle C_2m (all C(2m,2) pairs fail), H_0j = subdivision of a 2-edge-connected multigraph M on m
vertices with m+r edges; failing pairs inside H_0j = Σ_classes C(2k,2) over 2-edge-cut classes of M (k + 4C(k,2)).
answer's "two" = balanced split of m+r edges into J = r + min(m,2r) classes. Missing for Lean: the max number of
2-edge-cut classes of such M, and that no cross-pair 2-sets fail in the extremal G (all q,m,r). Not formalizable here.

## L-clb-805 (solid prove, 142 pts) — released missing_lemma
Statement: a de Morgan formula equal on the band 4..6 (of 12 inputs, 4 blocks of 3) to "one allowed value per block
summing to 0 mod 3", with fewer leaves than every AND/OR formula equal to it on the band.
- Monotone upper bound by hand: OR_{v∈Z3} [blocks01 sum v] ∧ [blocks23 sum -v] = 3·(6+6) = 36 leaves.
- Lean-friendly monotone lower bound: if for all p ≠ p' in a set P of band pairs (F x_p = 1, F y_p = 0)
  x_p ⊆ y_p' or x_p' ⊆ y_p, then every monotone ψ equal to F on the band has ≥ |P| leaves (induction: split P at
  AND by which child y_p fails, at OR by which child x_p satisfies; a leaf holds ≤ 1 pair).
- Tried P = {(x, (x\{(i,s_i)}) ∪ (block i minus s_i))}: 108 pairs, but x ⊄ y' for all p ≠ p' (equal sums force
  x = x'), so not fooling. Fooling bounds on 12 inputs stay far below formula sizes ~25-36: no certificate route.
- As in L-clb-804, a separation also needs DM size ≥ R+1 = 13 (read-once DM on the band is monotone).

## L-meta-171437 (open prove = refutation of "2(P - c0) ≤ C.size", 379 pts) — released missing_lemma
Need: m,k,P,w0 and a monotone C on M+P inputs, correct for k-clique(x) on all inputs with exactly M ones, with
C.size + 3 ≤ every monotone circuit for k-clique on w0 vertices, and C.size < 2(P - c0).
- For P ≥ M every x occurs (pad takes the rest), and C must read every x bit (flip a needed edge off, add one pad 1:
  a monotone C cannot drop to 0), so C.size ≥ M - 1 ≥ c0 - 1.
- k = 2 (OR of edges) and k = w0 (AND of c0 edges): floor = c0 - 1, impossible.
- If C reads no pad bits it computes k-clique on m vertices everywhere; restricting to w0 vertices (constant-0
  gates) gives a w0 circuit of size ≤ C.size + 2 < C.size + 3: so C must use the pad, and pad reads can only raise a
  monotone output (the adversary may place pad ones anywhere): no construction found. A refutation would also need a
  certified monotone clique lower bound on w0 vertices in Lean.

## L-lib-25661 (solid prove, 98 pts) — released missing_lemma
Statement: on a connected graph with positive edge weights, min fee of a legal 0/1 "binary leaf cover" x equals
W + Σ_t deficit(active t, S), with minimisers characterised level by level.
Reading: x_e = x(u,v)+x(v,u) ∈ {1,2}; an edge with x_e = 1 is "chosen" by exactly one endpoint, each vertex chooses
≤ 1 edge, leaves outside S must choose their edge, leaves in S choose none. fee = W + Σ w_e [x_e = 2], so the claim is
max-weight independent sets of a bicircular-type matroid via the threshold (greedy) decomposition, plus the exact
equality case. A general-graph Lean proof needs matroid/greedy machinery not on main: not attempted.

## L-clb-554 (open prove, 242 pts) — released missing_lemma
Statement: ∀ c, some monotone f with an s-gate AND/OR/NOT circuit has no NOT-free circuit of (n+s+2)^c gates equal to
f on levels e..e+c·log2 n. Known separations (Tardos / Razborov-type) use test inputs at far-apart levels
(cliques vs complete (k-1)-partite graphs), not inside a log-width band; the refutation route (replace ¬x_i by
thresholds of the others) is not exact on a band wider than one level. Both directions are research-level and
would need a superpolynomial monotone lower bound in Lean. Not attempted beyond this reading.

## L-lib-2216 (solid prove, 84 pts) — released missing_lemma
Statement: for all 1 ≤ h ≤ D, every subgraph of the (h+1)×(D+1) grid containing both long sides has a monotone
circuit of size ≤ 2000(D+1)(g+1)^2(3D+1)^g (g = D-h) deciding side-list 3-colourability with taps for every
side colour, and every such circuit has ≥ 6(D+1)-1 gates. Needs an explicit DP circuit construction with a
correctness proof for all h, D, G, plus a reads-every-input lower bound: far beyond one run. Not attempted.

## L-clb-701 (open prove, 105 pts; PAIR L-clb-690, source expects 690 at 75%) — released missing_lemma
Statement: ¬∃C: every pair of families (l-sets X, (l+g)-sets Y, no x ⊆ y) has a closest-pair protocol (find the
unique element of x \ y on near pairs) of depth ≤ C(g + log2 n).
- The families restrict which answers are possible: e.g. X = l-sets ∋ 0, Y = (l+g)-sets ∌ 0 gives answer 0 always
  (depth 0). A lower bound needs families whose near pairs force many distinct answers per rectangle, i.e. a
  monotone-KW lower bound restricted to pairs at distance g+2: not found, and a Lean proof would need a full
  rectangle-counting framework for these transcripts.

## L-pcx-759 (hard prove, 67 pts) — released missing_lemma
Statement: for every r ≥ 1, for the 3-colouring system of C_{2r+1} in strict PC over Z/3: no degree drop below
degree r+2, and some p of degree ≤ r derivable at degree r+2 but not r+1. Upper half has a paper route
(product of (x0 + x_{2j+1} + x_{2j+2})); the lower half (¬derivable at r+1, and the "no earlier drop" clause) needs a
PC degree lower bound (a level-by-level linear map / design) for all r; KNOWN says only scripts up to the 9-cycle.

## L-meta-171403 (solid prove, 593 pts) — released missing_lemma
Statement: for f, g built from literals by AND/OR/MAJ on disjoint variables, size(f xor g) ≤ s iff
(|V|-1+2m+min(p,q)) + (|W|-1+2m₂+min(p₂,q₂)) + 4 ≤ s. Looked for a small counterexample:
`python3 work/2026-12-06T1600Z/171403/cases.py` (tools/tt_exact.py, MONO=0, S = claim-1, pysat), 9 s total:
  x0^x1 T= 6 claim 4 S=claim-1: UNSAT
  (x0&x1)^x2 T= 120 claim 5 S=claim-1: UNSAT
  (x0&~x1)^x2 T= 210 claim 6 S=claim-1: UNSAT
  (x0|x1)^x2 T= 30 claim 5 S=claim-1: UNSAT
  (x0&x1)^(x2&x3) T= 30856 claim 6 S=claim-1: UNSAT
  (x0&x1)^(x2|x3) T= 30584 claim 6 S=claim-1: UNSAT
  (x0&~x1)^(x2&~x3) T= 8914 claim 8 S=claim-1: UNSAT
  maj(x0,x1,x2)^x3 T= 6120 claim 8 S=claim-1: UNSAT
  maj(x0,x1,~x2)^x3 T= 29070 claim 9 S=claim-1: UNSAT
  (x0&~x1&x2)^x3 T= 57120 claim 7 S=claim-1: UNSAT
All UNSAT at claim-1: consistent with the statement. A Lean proof needs gate elimination over all circuits for every
read-once (with MAJ) pair: not feasible here.

## L-meta-426 (solid prove, 57 pts) — released missing_lemma
Statement: p ≠ q, g nonconstant and ignoring x_p, x_q: size(¬x_p ∨ (x_q ∧ g)) ≤ s+3 ⇔ size(g) ≤ s.
Exact-size scan `python3 work/2026-12-06T1600Z/426/scan.py k` (tools/tt_exact.py, MONO=0; p = input 0, q = input 1, g on inputs 2..k+1):
- k=1: 2 tables, k=2: 14 tables: size(f) = size(g)+3 in every case (16:34Z, 5 s).
- k=3: 40 of 254 tables done in 7 min (timeout 420 s), all size(f) = size(g)+3, 0 mismatches.
Consistent with the statement. The Lean proof needs a gate-elimination argument saving 3 gates under x_p := 1,
x_q := 1 (the related merged L_meta_148367/148262 for ¬x_y ∧ g needed extra hypotheses and 70-115 KB): not attempted.
