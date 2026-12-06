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

## L-meta-171436 (open prove, 210 pts; twin of L-meta-171437) — released missing_lemma
Statement: a NOT-free level circuit for padded k-clique (exactly M ones), 3 gates under the w0-vertex monotone
floor, has ≥ 2(P - c0) gates.
- Derivable by hand: if C ignores a set U of ≥ M pad bits, every valid pad can sit inside U, so z ↦ C(embed z, 0)
  (+1 constant gate) computes k-clique on w0 vertices: contradiction with the 3-gate margin. So C reads ≥ P - M + 1
  pad bits, i.e. ≥ (P - M + 1 + M)/2 - 1 gates by fan-in: far from 2(P - c0).
- The claimed 2 gates per free pad bit needs a gate-elimination argument for monotone circuits on a slice; not found.

## L-pcx-134 (open prove, 14400 pts) — released missing_lemma
Statement: no Res(⊕) refutation of BPHP(5 pigeons, 2^2 holes) with ≤ 127 lines (merged upper bound 158,
L_pcx_137). A lower bound over all Res(⊕) derivations of that length has no known certificate method here.

## L-clb-838 (solid prove per desk, open per KNOWN, 78 pts) — released missing_lemma
Statement: a polynomial-size circuit mu(P, x) monotone on the band e..e+c·log2 n for every program P and equal to P
there when P is band-monotone. KNOWN: only n^(O(log n)) constructions on record; fixed-query filters fail.
Research-level; not attempted beyond reading.

## L-lib-26035 (hard prove, 168 pts) — released statement_seems_false
Statement: some decision tree with ≤ 51 leaves finds, for every assignment of 17 variables, one of the 18 given
three-code clauses whose literals are all equal (code c: variable c/2, value A(c/2) xor (c%2)).
Calculation: exact DP over all 3^17 = 129,140,163 partial assignments (`gcc -O2 work/2026-12-06T1600Z/26035/dp.c; /tmp/dp26035 tree.txt`,
8.6 s): a leaf is allowed exactly when some clause has all three variables set with equal literal values (the
assignments reaching a node are all extensions of its path, and no clause repeats a variable); otherwise
L(ρ) = min over unset v of L(ρ,v=0) + L(ρ,v=1). Result: min leaves at root = 52 (tree with 103 nodes in
work/2026-12-06T1600Z/26035/tree.txt). So no tree with ≤ 51 leaves exists; the KNOWN 52-leaf tree is optimal; the opposite row
L-lib-26050 is true. A Lean lower-bound certificate by requirement propagation needs explicit bounds ≥ 3 on
3,294,932 states (`work/2026-12-06T1600Z/26035/cert.c`, 8.5 s): far over 512 KiB. dp.c sha256 prefix e60cdd2df95022b7.

## L-meta-171456 (open prove, 207 pts) — released missing_lemma
Superpolynomial monotone-slice clique lower bound (equivalent on one slice to a general circuit lower bound, i.e.
the P ≠ NP step itself). Not attempted.

## L-clb-562 (open prove, 259 pts) — released missing_lemma
Superpolynomial de Morgan vs NOT-free formula separation on a log-width band (open both ways). Not attempted.

## L-meta-20734 (solid prove, 53 pts) — released statement_seems_false
Statement: RepSizeAtMost (5×5 mask 14877696) 6. Matrix (rows u, bit 5u+v): rows 0,1 empty; row 2 = {0};
row 3 = {1,2}; row 4 = {1,2,3}.
Hand: (r3∨r4∨c0) ∧ (r2∨c1∨c2) covers {3,4}×{1,2} ∪ {2}×{0} in 5 gates; + r4∧c3 and an OR = 7.
SAT (tools/promise_sat.py, MONO=1, one row + one column promise):
- S=6 with SYM=1: UNSAT (vars 468, clauses 56745, < 1 s); S=6 without SYM: UNSAT (vars 468, clauses 56501, < 1 s).
- S=7: SAT [or 6 7, or 2 10, or 8 11, or 3 5, and 11 13, or 4 14, and 12 15], verified True.
Least size 7 > 6: statement false.

## L-meta-22930 (solid prove, 54 pts) — released statement_seems_false
Statement: monotone fan-in-2 circuit of ≤ 5 gates for the two-lit function of mask 314 on 6 points (bit 6·min+max;
points with i = j included). Mask 314 = bits 1,3,4,5,8: pairs 0-1, 0-3, 0-4, 0-5, 1-2 (no diagonal).
Hand: x0∧(x1∨x3∨x4∨x5) ∨ x1∧x2 = 6 gates.
SAT (tools/promise_sat.py twolit 6 314 S, MONO=1): S=5 with SYM=1, three solvers (tools/twolit_auto.sh): UNSAT;
S=5 without SYM: UNSAT (vars 280, clauses 18410, < 1 s); S=6: SAT [and 1 2, or 0 6, or 1 3, or 5 8, or 4 9,
and 7 10], verified. Least size 6 > 5: statement false.

## L-meta-20717 (solid prove, 53 pts) — released statement_seems_false
Statement: RepSizeAtMost (5×5 mask 7537664) 5. Rows 0,1 empty; row 2 = {0}; row 3 = {1,2}; row 4 = {0,1,2}.
SAT (tools/promise_sat.py rep 5 5 7537664 S, MONO=1, no SYM): S=5 UNSAT (vars 380, clauses 40914, 1 s);
S=6: SAT [('or', 6, 7), ('or', 2, 4), ('or', 3, 4), ('and', 5, 11), ('and', 10, 12), ('or', 13, 14)] verified True .
Represents.lean: constants are gates, missing wires read false, copies cost a gate, so the SAT model (two distinct
earlier wires per gate) loses nothing. Least size > 5: statement false.

## L-lib-28442 (solid prove, 33 pts) — released statement_seems_false
Statement: the clause set Cls(Ring 8 22) with s = 0, t = 1 (unit x0, unit ¬x1; for each vertex w: ¬x_w ∨ OR x_succ and
x_w ∨ OR ¬x_succ) has a resolution refutation with every resolvent non-tautological and of ≤ 4 literals.
- `python3 work/2026-12-06T1600Z/28442/issat.py` (cadical153): UNSAT (the set is unsatisfiable).
- `python3 work/2026-12-06T1600Z/28442/sat4.py 8 22 4`: width-4 saturation (all non-tautological resolvents of ≤ 4 literals, forward
  subsumption, which keeps width-bounded refutation complete) ends after 12 s with 17,946 clauses and NO empty clause.
  So no width-4 refutation exists: statement false (the opposite row holds; its hand-in would be this closed set,
  ~18k clauses, likely too heavy for a kernel check).
- Width 5: saturation unfinished after 300 s.

## L-lib-3368 (solid prove, 38 pts) — released missing_lemma
General sharp crossing-deletion bounds (all q, n, m, both an upper statement and a construction) for list propagation from a transversal clique; desk says reserved for the contributor who reported a file. Not attempted.

## L-clb-164 (solid refute, 14400 pts) — released missing_lemma
Rule out a shared AND/OR circuit of <= 15 gates for 4x4 mask 857 and its complement: a lower bound needing an exhaustive-search certificate (earlier runs: such certificates are hundreds of KB). Not attempted.

## L-meta-171510 (solid refute, 31 pts) — released missing_lemma
Statement: ¬ RepSizeAtMost (5×5 mask 11770880) 6. Matrix: rows 0,1 empty; rows 2,3 = {0,1,2}; row 4 = {0,1,3}.
- promise_sat rep MONO=1 S=6: UNSAT (true statement; value ≥ 7).
- Template: merged L_meta_10361 (¬ ≤ 10 for mask 3257437): witness pairs (p,q) per input (goal p=1,q=0, only that
  input separates) force every essential input into the live set; live_card gives |live| ≤ k+1.
- Essential inputs here: r2, r3, r4, c0, c1, c2, c3 (7) → only k ≥ 6. Ruling out k = 6 needs the equality case
  (6 gates, 12 slots, 7 inputs + 5 gates each used once ⇒ read-once formula on the 7 inputs) plus a check that no
  read-once monotone formula matches the 25 points, or a kernel search like 10361's Small part. Not finished in time.

## L-clb-475 (solid prove, 30 pts) — PROVED, PR https://github.com/open-goat/pequalnp-proofs/pull/218945
Statement: ranks r m ω non-decreasing in m < L, r L ≤ R, |E| ≤ K ⇒ some m < L and ω with
#{χ : rise at m or E, block m := χ} · L · N^L ≤ (R·N^L + L·K)·N, N = c^q.
Proof (averaging): for m < L, Σ_ω #{χ : P(ω[m:=χ])} = N · #{ω' : P ω'} via the involution
(ω, χ) ↦ (ω[m:=χ], ω_m) on Ω × blocks (Equiv.sum_comp). Σ_m #{rise_m} = Σ_ω #rises ≤ Σ_ω (r L ω - r 0 ω) ≤ R·N^L
(induction: Σ_{m<n}[rise] + r 0 ≤ r n). So Σ_{m,ω} count ≤ N(R N^L + L K); if every (m,ω) exceeded the bound,
summing over the L·N^L pairs contradicts it. Lean: work/2026-12-06T1600Z/475/L_clb_475.lean, lake env lean clean,
pnp.sh check passed.

## L-lib-28551 (solid prove, 30 pts) — released out_of_time
Statement: Cls(Ring 7 12), s=0, t=1 has no width-6 resolution refutation (hand-in: a clause family containing the
axioms, closed under width-6 non-tautological resolution up to subsumption, without the empty clause).
`timeout 600 python3 tools/width_sat.py 7 12 6`: unfinished after 600 s (17:15-17:25Z). Even if it closes, the
family is likely far over what a kernel closure check (all clashing pairs) can handle.

## L-meta-171458 (open refute, 707 pts) — released missing_lemma
Polynomial AND/OR circuits for clique on the half-edge slice (= P = NP direction on this layer). Not attempted.

## L-lib-28568 (solid prove, 38 pts)
Statement: Ring graph, 7 rings of 16 places, starts at places 0 and 8 of the innermost ring: its clause set has a
resolution refutation with 5 literals a clause.
`timeout 900 python3 tools/width_sat.py 7 16 5 work/2026-12-06T1600Z/28568/der.pkl 0 8` (width_sat.py now takes s t
as argv 5,6), started 17:25:43Z.
Result: unfinished at the 900 s timeout (17:40:43Z), no empty clause found. Released out_of_time 17:40Z.

## L-lib-28456 (solid prove, 48 pts) — released statement_seems_false
Statement: Ring graph, 9 rings of 20 places, starts 0 and 10: Cls(Ring 9 20) 0 10 has a resolution refutation with
≤ 4 literals a clause.
`time timeout 1200 python3 tools/width_sat.py 9 20 4 work/2026-12-06T1600Z/28456/der.pkl 0 10`: SATURATED without
empty clause, 13,316 clauses, 6.5 s. So no width-4 refutation (the opposite row holds).

## L-lib-28798 (solid prove, 30 pts)
Statement: N = [[1,9],[2,11],[3,4],[4,12],[5,14],[6,7],[7,15],[0,8],[0,17],[1,10],[1,2],[2,3],[4,13],[4,5],[5,6],
[7,16],[7,8],[0,1]] (18 vertices, 36 arcs); every M ⊇ N with each vertex having ≥ 3 distinct out-neighbours (no loops,
< 18) has infinite walks from 3 and from 5 with disjoint vertex sets.
- `python3 28798/check.py`: the desk's base (N + 0>2,1>3,2>14,3>5,5>3,7>3,8>1,9>2,10>4,11>12,12>0,13>0,14>12,15>8,
  16>12,17>12) has no disjoint walks; all 15×15 completions of vertices 4 and 6 DO have disjoint walks (0 counterexamples,
  1 s). Test = vertex-disjoint lassos (DFS over simple paths from 3; for each lasso set S, sink-peeling decides
  whether 5 reaches a cycle avoiding S).
- `python3 28798/search.py` (full backtracking, one added arc per vertex, BFS order from 3,5; prune when the partial
  graph already has disjoint walks, which is monotone): no output in 600 s (17:42-17:52Z).
- C port `28798/search.c` (`/tmp/search28798 3 5 4 12 6 7 14 13 15 0 8 16 1 9 17 2 11 10`): ~18k nodes/s, reaches
  depth 17 within the first 1M nodes; the tree is far too big for the remaining time.
- Result at 18:01Z: 8.4M nodes in 508 s, no counterexample, unfinished. Released out_of_time.

## L-meta-20928 (solid prove, 90 pts) — released statement_seems_false
Statement: RepSizeAtMost (fun (u : Fin 4) (v : Fin 5) => (40447).testBit (5u+v)) 6 (AND/OR fan-in ≤ 2, ≤ 6 gates).
`MONO=1 python3 tools/promise_sat.py rep 4 5 40447 S` (cadical153, <1 s each): S=4 UNSAT, S=5 UNSAT, S=6 UNSAT.
(Constants/fan-in-1 gates never help a non-constant table; 40447 is neither 0 nor all 20 bits.) Statement false.

## L-clb-772 (open prove, 1998 pts) — released missing_lemma
Closest-pair protocol of depth D + C(g + log n) from per-level depth-D formulas ("max, not sum"); open, the report
expects the twin L-clb-774. Not attempted (no route; the known replay gives only the sum bound).

## L-lib-25876 (open prove, 1255 pts) — released statement_seems_false
Statement: the given 37-variable, 53-clause NAE list has a fold Cp (vars = clauses, NAE-unsat, minimal, maps onto the
list by a literal map f) with ≤ 55 clauses.
- `python3 25876/fold.py 0` (cadical153 on the NAE→CNF encoding): the list is unsat, 37 vars, 53 clauses, minimal
  (every clause deletion SAT). Every single occurrence split (159) gives SAT; splits are monotone (more splitting is
  weaker), so no fold with 0 extra clauses.
- `python3 25876/fold2.py seed 200` for seeds 1-4 (800 trials: add 1-2 copies of given clauses, then random greedy
  splits keeping unsat): best = 55 clauses, 43 vars (deficiency 12; a fold needs 0). <1 min.
Heuristic evidence only (greedy), but the gap is 12 variables.

## L-clb-702 (open prove, 363 pts) — released missing_lemma
Closest-pair depth lower bound C(g + log² m) for perfect matching on a band; research lower bound (twin L-clb-691
expected at 55%). Large g is no shortcut: the trivial protocol fits when g ~ m². Not attempted.

## L-clb-691 (open prove, 3567 pts) — released missing_lemma
Twin of L-clb-702: closest-pair protocol of depth C(g + log² m) for perfect matching on a band. Open; near the
Raz–Wigderson monotone-matching depth bound territory. Not attempted.

## L-gct-219 (solid prove, 14400 pts) — released missing_lemma
Statement: no 7-dim linear space of 4×5 complex matrices on which P(X) = Σ_{injections σ} Π_i (1 + x_{iσ(i)}) ≡ 120.
Hand calculation: homogeneous parts of P − 120: degree 1 = 24·Σ_{ij} x_ij (each entry lies in 4·3·2 = 24
injections); degree 2 = 6·Σ_{i<i', j≠j'} x_ij x_i'j' = 3·[(Σx)² − Σ_i r_i² − Σ_j c_j² + Σ x_ij²]; degree 3, 4 =
(multiples of) sums of 3×3 / 4×4 sub-permanents. The degree-1 zero set is a 19-dim hyperplane, and any quadratic form on
ℂ^19 has a totally isotropic subspace of dim ≥ ⌊19/2⌋ = 9 ≥ 7. So the suggested degree-1+2 route cannot rule
out dimension 7; the cubic/quartic permanent parts are needed (research-level). Not attempted further.

## L-pcx-134 (again, 18:05Z) — released missing_lemma (Res(⊕) BPHP 5→4 length lower bound 127; see earlier entry)

## L-clb-465 (again, 18:05Z) — released missing_lemma (same reason as the earlier entry; 30 min left)

## L-meta-171456 (again, 18:05Z) — released missing_lemma (a P ≠ NP step; same as the earlier entry)

## L-clb-809 (solid prove, 165 pts) — released missing_lemma
Band 4-6 of 12 vars, sum-mod-3 function: every DM formula has an AND/OR formula at most as large. Needs certified exact
formula-size minima on 2,211 band points (the computation the desk itself lists as to be done). Not feasible in 29 min.

## L-lib-28632 (solid prove, 53 pts) — released statement_seems_false
Statement: Cls(Ring 8 22) 0 11 has a resolution refutation with ≤ 5 literals a clause.
New C port tools/width_sat.c (gcc -O2 -o /tmp/ws/width_sat; usage: width_sat k m w s t). Checks: Ring 8x22 w4 s0 t1
SATURATED 18,476 clauses (Python: 17,946; counts depend on order), Ring 9x20 w4 0 10 SATURATED 13,436 (Python 13,316);
Ring 2x4 w4 0 2 EMPTY, Ring 2x6 w4 0 3 EMPTY.
`/tmp/ws/width_sat 8 22 5 0 11`: SATURATED without empty clause, 294,236 clauses, 273 s. No width-5 refutation.

## L-clb-611 (open prove, 515 pts) — released missing_lemma
Superpolynomial NOT-free formula lower bound for a threshold function on log n + 1 middle levels; research-level.

## L-clb-553 (open prove, 634 pts) — released missing_lemma
Twin of L-clb-611. Likely TRUE via the literature: monotone weighted threshold functions have polynomial-size
monotone formulas (Beimel–Weinreb 2006, from memory, unchecked); restricting to the band only helps. Formalizing that
construction is far beyond the 24 min left.

## L-pcx-121 (open prove, 14400 pts) — held at the pause, released out_of_time, in logs/CARRYOVER.md
Statement: ∃ π, IsLinRefutation (PHP 4 3) π ∧ π.length ≤ 55 (Res(⊕), lines = axioms + resolvents + SEMANTIC
weakenings, Defs/ProofComplexityLin.lean).
Reduction: a parity decision tree for "find a falsified clause" with L leaves using A distinct axioms gives a
refutation of A + 2L − 1 lines (each leaf: axiom line, then weaken to the clause of negated path equations; each
internal node querying f: resolve the two children on (f,false)/(f,true)). Need A + 2L − 1 ≤ 55 (L ≤ 17 if A = 22).
`python3 pcx121/dt.py`: minimum ORDINARY decision tree for PHP(4,3) has 43 leaves (DP over 3^12 states, 2 s) -> ≥ 107
lines by this route; ordinary trees are not enough. Parity trees / DAG sharing not searched yet.

## L-lib-28568 follow-up (after release, 18:23-18:31Z)
`/tmp/ws/width_sat 7 16 5 0 8` (C port): SATURATED without empty clause, 300,078 clauses, 457 s. So the prove row
(width-5 refutation of Cls(Ring 7 16) 0 8) is FALSE; the unit was already released out_of_time at 17:40Z.
L-pcx-121: pdt.py 2 reached budget 6 (> 6 leaves) by 18:23Z; killed at the pause. Released out_of_time 18:31Z (CARRYOVER written).
