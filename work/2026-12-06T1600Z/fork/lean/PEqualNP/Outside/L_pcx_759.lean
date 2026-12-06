import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_pcx_759 : (∀ r : ℕ, 1 ≤ r → let C : SimpleGraph (Fin (2 * r + 1)) := SimpleGraph.fromRel (fun u v : Fin (2 * r + 1) => PEqualNP.ProofComplexity.cycleAdj (2 * r + 1) u.val v.val); let F := PEqualNP.ProofComplexity.color3System C; (∀ k : ℕ, 1 ≤ k → k ≤ r + 1 → ∀ p : MvPolynomial (Fin (2 * r + 1)) (ZMod 3), PEqualNP.ProofComplexity.PC3Derivable F k p → p.totalDegree < k → PEqualNP.ProofComplexity.PC3Derivable F (k - 1) p) ∧ (∃ p : MvPolynomial (Fin (2 * r + 1)) (ZMod 3), p.totalDegree ≤ r ∧ PEqualNP.ProofComplexity.PC3Derivable F (r + 2) p ∧ ¬ PEqualNP.ProofComplexity.PC3Derivable F (r + 1) p)) := by
  sorry
