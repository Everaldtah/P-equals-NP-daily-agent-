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
