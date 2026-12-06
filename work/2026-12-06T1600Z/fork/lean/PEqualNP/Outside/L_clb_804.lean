import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_804 : (
  ∃ (T : Fin 6 → Finset (Fin 18)) (φ : PEqualNP.MetaComplexity.DMFormula (6 * 2)),
    (∀ b : Fin 6, (T b).card = 3) ∧
    (∃ s : Fin 6 → Fin 2, (∀ b c : Fin 6, s b = 1 → s c = 1 → b ≠ c → Disjoint (T b) (T c)) ∧
      ∀ (p : Fin 18) (b : Fin 6), p ∈ T b → ∃ c : Fin 6, s c = 1 ∧ p ∈ T c) ∧
    (∀ x : Fin (6 * 2) → Bool, (∑ i, (x i).toNat) ∈ Finset.Icc 6 8 →
      (φ.eval x = true ↔ ∃ s : Fin 6 → Fin 2,
        (∀ b c : Fin 6, s b = 1 → s c = 1 → b ≠ c → Disjoint (T b) (T c)) ∧
        (∀ (p : Fin 18) (b : Fin 6), p ∈ T b → ∃ c : Fin 6, s c = 1 ∧ p ∈ T c) ∧
        ∀ b : Fin 6, x (finProdFinEquiv (b, s b)) = true)) ∧
    ∀ ψ : PEqualNP.ReadOnceFormula.Formula (6 * 2),
      (∀ x : Fin (6 * 2) → Bool, (∑ i, (x i).toNat) ∈ Finset.Icc 6 8 →
        (ψ.eval x = true ↔ ∃ s : Fin 6 → Fin 2,
          (∀ b c : Fin 6, s b = 1 → s c = 1 → b ≠ c → Disjoint (T b) (T c)) ∧
          (∀ (p : Fin 18) (b : Fin 6), p ∈ T b → ∃ c : Fin 6, s c = 1 ∧ p ∈ T c) ∧
          ∀ b : Fin 6, x (finProdFinEquiv (b, s b)) = true)) →
      φ.leaves < ψ.leaves.length
  ) := by
  sorry
