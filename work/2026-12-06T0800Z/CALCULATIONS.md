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

## L-lib-25911 (hard prove, 100 pts): a fold (square minimally NAE-unsat cut list Cp, ≤ 37 clauses, f: Cp → Cl) exists
Cl: 37 NAE clauses over 27 variables (listed in the statement; all literals positive).
- 25911/fold.py (pysat glucose4, NAE encoded as C and ¬C): Cl is NAE-unsat; removing ANY one clause makes it NAE-sat
  (Cl is minimally unsat; my first printout's label "critical 0" counted clauses whose removal stays unsat: none).
- Pull-back: a NAE assignment of the image clauses pulls back along f, so the image of Cp must be NAE-unsat, hence all 37
  clauses of Cl; with Cp.length ≤ 37, Cp has exactly 37 clauses, one per Cl clause: Cp is a cut of Cl, needing
  37 - 27 = 10 extra copies.
- 25911/split.py: every single-occurrence split (200 random orders) gives a NAE-sat list.
- 25911/split2.py: for every variable v (degree 2..8) and every nontrivial bipartition of its occurrences (new copy for
  one class): NAE-sat in all cases (0 unsat bipartitions for all 27 variables).
- Any cut with ≥ 2 copies of some v relaxes the bipartition {one class, rest of v} (others merged): a NAE assignment of
  that bipartition lifts to the cut. So every cut with > 27 variables is NAE-sat: no fold of length ≤ 37 exists.
  The statement is false (its refutation would need these ~1.4k NAE witnesses + the lifting lemma in Lean: not done).

## L-clb-727 (solid prove, 30 pts): IP_m computed by and/or/maj output gate of F wires over fan-in-W gates of one-party bits ⇒ 2^m ≤ 8F²(W+2)
- Loophole check on the circuit semantics (Defs/CircuitLowerBounds.lean): bottom gates may be any op incl. mod/maj, but
  all GateOp evals are symmetric, so the sketch's step (ii) still holds; self/forward references read false (constants);
  output < N gives a one-party bit (not IP for m ≥ 1); missing output gives false. No counterexample.
- Small cases: m ≤ 4 trivially (RHS ≥ 16 for F ≥ 1; F = 0 gives a constant). m = 6, F = 1: a single symmetric gate of
  W ≤ 5 one-party wires has a communication matrix of rank ≤ W+1 ≤ 6 < 63 (rank of the ±IP matrix minus J), so impossible.
- Full proof needs Lindsey's lemma + discrepancy summation over arbitrary circuits: released missing_lemma at 09:56Z.

## L-lib-25898 (hard prove, 114 pts): 68-clause / 48-variable NAE list has a fold of ≤ 68 clauses
- `python3 tools/nae_fold.py L-lib-25898` (output 25898/fold.out, 0.15 s): NAE-unsat; every single-clause removal is
  NAE-sat (minimal); 1144 bipartitions (all variables, degrees 2..9): 0 stay unsat. Solver sanity checks: Cl + a
  duplicate of clause 0 with one fresh variable is unsat (True); Cl minus clause 0 is sat (True).
- Same argument as L-lib-25911: a fold of ≤ 68 clauses would be a cut of all of Cl with 20 extra copies, and every such
  cut relaxes an (all-sat) bipartition. Statement false: released statement_seems_false 09:55Z.

## L-meta-171436 (open prove, 107 pts): padded k-clique level circuit 3 gates under the w₀ clique floor has ≥ 2(P - c₀) gates
- Small cases by hand: k = 2 (OR of x) and k = m (AND of x) cost M - 1 gates with no pad; the floor on w₀ is then
  c₀ - 1 ≤ M - 1, so "C.size + 3 ≤ floor" is false and the statement is vacuous there; same for m = w₀ = k = 3 (floor 2).
  A non-vacuous case needs C to beat the monotone floor by using the pad as negations (Berkowitz slice trick:
  ¬x_e = [at least M of the other bits] on the level), which reads the pad. No counterexample; proof is research-level
  (restriction by pad bits + gate elimination over Monotone2 circuits for all parameters). Released missing_lemma 10:15Z.
- Read-count bound (for the record): if C ignores all pad bits outside a set R with P - |R| ≥ M, then C(x, 0_R) = clique(x)
  for every x, and restricting to w₀ vertices (one constant gate each step) gives a monotone circuit of size ≤ C.size + 2 for
  clique on w₀, contradicting the hypothesis. So C reads ≥ P - M + 1 pad bits, and C.size ≥ (wires read) - 1. For k = 2
  C reads all M edge bits too, so C.size ≥ P ≥ M > c₀ - 4 ≥ floor - 3: the statement is vacuous for k = 2. In general this gives
  only ~1 gate per pad bit; the claimed 2 per bit needs a finer gate-elimination argument.
