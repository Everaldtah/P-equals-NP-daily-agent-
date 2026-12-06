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

## L-pcx-167 (open prove, 14400 pts): ∃ resolution refutation of PHP 5 4 (no weakening, axioms count as lines) with ≤ 139 lines
Known on main: ≤ 156 (L_pcx_724), ¬ ≤ 109 (L_pcx_162). For PHP 4 3: ≤ 59 (L_pcx_153), ¬ ≤ 51 (L_pcx_150).
- PHP is minimally unsatisfiable, so all 45 axioms are lines: ≤ 139 needs ≤ 94 resolution steps.
- Classic K-scheme: K(Q,H) = ∨_{i∈Q, j∉H} x_ij ("Q does not fit in H"), |Q| = |H|+1, Q initial segments; node cost k(k+1)
  (k conversions of k steps + k resolutions with A_q). Levels |Q|=2..5: 4·2 + 6·6 + 4·12 + 1·20 = 112 steps → 157 lines.
- Exact SAT (pcx167/minres.py m n L, cadical 1.9, axioms free): PHP 3 2: L=8 UNSAT, L=9 UNSAT, L=10 SAT → minimum 10 steps
  = 19 lines (equals the K-scheme). PHP 4 3 L=36 and L=34: unfinished after ~30 min (killed).
- State-DAG model (pcx167/dag.py: clauses (Q, listed holes O, side literals S), rules pigeon-split with shared A_q prefixes and
  conversion, min-cost AND/OR DAG by RC2 MaxSAT): PHP 3 2 cost 10, PHP 4 3 cost 36 (= 58 lines, 1 below main's 59;
  gen.py wrote d43.json, 58 lines). PHP 5 4: 3911 states, RC2 unfinished after 30 min; local search (ls.py, 2 seeds, ~5 min)
  stayed at 112. No ≤ 94-step refutation found. Released out_of_time 09:20Z.

## L-pcx-177 (open prove, 14400 pts): ∃ Res(⊕) refutation of PHP 5 4 with ≤ 106 lines (desk: shortest is in [93, 157])
- PHP 5 4 is minimally unsatisfiable (dropping any clause leaves a satisfiable set: e.g. drop ¬x_aj∨¬x_bj, put a, b in j
  and the other 3 pigeons in the other 3 holes), so every refutation has all 45 axiom lines: ≤ 61 derived lines allowed.
- Semantic view: a line ↔ its falsifying set, an affine subspace; resolution on f = split a subspace by f; weakening =
  pass to a contained subspace (1 line). A refutation = parity decision DAG, leaves inside axiom sets
  {x_i0=..=x_i3=0} (codim 4) or {x_aj=x_bj=1} (codim 2).
- Clausal weakening cannot shorten plain resolution (weakening elimination), so the saving must come from parity forms.
  Under the hole axioms y_h = Σ_i x_ih is the occupancy of hole h, but the contradiction is a count (5 > 4), not a parity;
  no parity split found that shares the K-scheme's conversions (80 of its 112 steps). No search tool built in the time left.
