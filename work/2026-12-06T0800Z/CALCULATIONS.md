# Calculations, run 2026-12-06T0800Z

## L-meta-171444 (open prove, 105 pts)
Statement: no μ : (N : ℕ) → (Fin (N(N-1)/2) → Bool) → ℕ with (1) ω ≤ μ ≤ χ, (2) relabelling invariance, (3) monotone in edges,
(4) universal vertex adds 1, (5) isolated vertex adds 0 (N ≥ 1), (6) disjoint union = max, (7) ∃ d ∀ N t: threshold t ≤ μ has a
fan-in-2 circuit of size (N+2)^d, (8) ∃ c ∀ d ∃ N ≥ d ∃ t e: no monotone fan-in-2 circuit of size (N+2)^d agrees with the
threshold on all inputs with e ≤ #edges ≤ e + (log₂ N)^c.
- Consistency of (1)-(6): μ = clique number ω satisfies all six (pairIdx u v = max*(max-1)/2+min is symmetric, colex order,
  so x is a prefix of z in (4),(5),(6)). μ 0 x = 0 is forced by (1) (q = 0 colouring of Fin 0), μ 1 x = 1. No contradiction
  among (1)-(6).
- So the statement needs (7) ⇒ ¬(8): a monotone simulation of a poly-size general circuit on a polylog edge band.
- Berkowitz slice trick, worked out: in an NNF circuit for monotone f replace ¬x_i by T_k(x without x_i). Gives G_k with
  G_k = f on slice k, G_k ≤ f on lighter inputs, G_k ≥ f on heavier inputs. Tried combinations on the band [e, e+w]:
  OR_k (T_k ∧ G_k) is ≥ f (garbage above), OR_k (T_k ∧ AND_{j≥k}(G_j ∨ T_{j+1})) = f ∧ AND_{j>m} G_j ≤ f (garbage below).
  Neither equals f on the band; no width-w simulation found. This is the open part (and the Tardos-type candidate
  ⌈θ(complement)⌉ satisfies (1)-(6), so (7)+(8) cannot be ruled out from the laws alone without such a simulation).
- No Lean attempt: the needed lemma (monotone band simulation, formalised for all N) is far beyond one run.
