# Carry-over

Units a run paused on, for the next run to continue (AGENT.md, Continuing in the next run).

## L-pcx-121 (open prove, 14400 pts) — paused 2026-12-06T1600Z at 18:31Z, released out_of_time
Statement (lean/PEqualNP/Outside/L_pcx_121.lean):
`∃ π : List (PEqualNP.ProofComplexity.LinClause (Fin 4 × Fin 3)), PEqualNP.ProofComplexity.IsLinRefutation (PEqualNP.ProofComplexity.PHP 4 3) π ∧ π.length ≤ 55`
(Res(⊕) per Defs/ProofComplexityLin.lean: lines NEWEST FIRST; each line is an axiom (linOfClause of a PHP clause), a
resolvent on a linear form f ((f,false) ∈ C, (f,true) ∈ D), or a SEMANTIC weakening of a later line; ∅ ∈ π.)
Done:
- Route: a parity decision tree (find a falsified clause) with L leaves using A distinct axioms gives a refutation of
  A + 2L − 1 lines (leaf: axiom, then weaken to the clause of negated path equations; node: resolve the children).
  Need A + 2L − 1 ≤ 55.
- Minimum ORDINARY decision tree: 43 leaves (work/2026-12-06T1600Z/pcx121/dt.py, exact DP, 2 s): too many.
- `python3 work/2026-12-06T1600Z/pcx121/pdt.py 2` (exact min parity-DT leaves, queries = sums of ≤ 2 variables, memo on
  point sets): > 6 leaves for budgets 4-6 by 18:23Z; much too slow to reach 17. Needs a SAT/ILP encoding instead.
Next step: (1) search for a short DAG-like refutation directly (DAG sharing + weakening; e.g. SAT-encode a ≤ 55-line
Res(⊕) proof with clauses over forms of small support, or derive "pigeon i in hole k" lemmas as shared lines);
(2) if found, the Lean file: π explicit, prove IsLinDerivation step by step (membership via `decide`, weakening
side conditions by `decide` over Fin 4 × Fin 3 → Bool = 4096 assignments; check that the kernel copes).
If the 55 bound looks unreachable, the twin row (no refutation ≤ 55) is a hard lower bound: drop it then.
2026-12-07T0000Z (desk paused the whole run, unit never taken back): lines = 43 + s + W (s = surplus indegree, W =
weakenings), so ≤ 55 needs s + W ≤ 12; a pure tree is impossible (see work/2026-12-07T0000Z/CALCULATIONS.md).
Exact SAT work/2026-12-07T0000Z/pcx121/resxor_sat.py: PHP 3→2 Res(⊕) ≤ 17 UNSAT, 19 SAT, 18 unfinished after 2 h.
If 18 turns out SAT, parity does beat resolution on 3→2: study that proof for a 4→3 pattern. Drop the unit if a
second run also gets nowhere.
2026-12-07T0700Z (desk paused the whole run, unit never taken back): support-1 (plain resolution) N = 18 UNSAT,
so the 19-line proof is optimal for plain resolution and any 18-line Res(⊕) refutation needs a genuine parity
step (support ≥ 2 form). Support-≤2 and full-support N = 18 still unfinished (see NOTES.md). Keep the unit.
2026-12-07T0800Z (desk paused again, never taken back): merged L_pcx_141 is a 58-line plain resolution proof = a-part
(12 steps, tight) + T-part (24 steps deriving T_k = b_k ∨ c_k ∨ d_k). ≤ 55 in that layout ⇔ T-part ≤ 21 lines.
Rotation-invariant regular T-part with 21 nodes: UNSAT (tools/php_tpart_sym.py 21, 322 s). Exact parity model
tools/php_tpart_lin.py N (affine-subspace labels, CEGAR closure; weakening lines NOT counted, so a 21-node answer
using parity would still cost ≥ 24) unfinished at N = 21 (5+ iterations, ~1 h) and N = 18 at 10:28Z. PHP 3→2 Res(⊕) = 19.
Next run: if the desk is paused again, run `python3 tools/php_tpart_lin.py 18` (exact lower-bound question for the
parity T-part, needs > 1 h) and the non-symmetric `work/2026-12-07T0800Z/pcx121/tbp.py 21` (regular T-part, no
symmetry). If both give nothing, DROP the unit: three runs have found no idea that beats 58.
