import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_809 : (
  ¬ (∃ φ : PEqualNP.MetaComplexity.DMFormula (4 * 3),
    (∀ x : Fin (4 * 3) → Bool, (∑ i, (x i).toNat) ∈ Finset.Icc 4 6 →
      (φ.eval x = true ↔ ∃ s : Fin 4 → Fin 3, (∑ b, (s b : ℕ)) % 3 = 0 ∧
        ∀ b : Fin 4, x (finProdFinEquiv (b, s b)) = true)) ∧
    ∀ ψ : PEqualNP.ReadOnceFormula.Formula (4 * 3),
      (∀ x : Fin (4 * 3) → Bool, (∑ i, (x i).toNat) ∈ Finset.Icc 4 6 →
        (ψ.eval x = true ↔ ∃ s : Fin 4 → Fin 3, (∑ b, (s b : ℕ)) % 3 = 0 ∧
          ∀ b : Fin 4, x (finProdFinEquiv (b, s b)) = true)) →
      φ.leaves < ψ.leaves.length)
  ) := by
  sorry
