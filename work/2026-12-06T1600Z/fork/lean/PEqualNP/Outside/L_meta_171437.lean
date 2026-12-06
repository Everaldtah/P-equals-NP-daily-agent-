import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171437 : (
  ¬ (∀ (m k P w₀ : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
      let M := m * (m - 1) / 2
      let c₀ := w₀ * (w₀ - 1) / 2
      let clqOn : ℕ → List Bool → Bool := fun w l =>
        decide (∃ K : Finset (Fin w), K.card = k ∧ ∀ i ∈ K, ∀ j ∈ K, (i : ℕ) < (j : ℕ) →
          l.getD ((j : ℕ) * ((j : ℕ) - 1) / 2 + (i : ℕ)) false = true);
      2 ≤ k → k ≤ w₀ → w₀ ≤ m → M ≤ P →
      PEqualNP.MetaComplexity.Monotone2 C →
      (∀ (x : Fin M → Bool) (y : Fin P → Bool), (List.ofFn x ++ List.ofFn y).count true = M →
        C.eval (List.ofFn x ++ List.ofFn y) = clqOn m (List.ofFn x)) →
      (∀ D : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 D →
        (∀ z : Fin c₀ → Bool, D.eval (List.ofFn z) = clqOn w₀ (List.ofFn z)) → C.size + 3 ≤ D.size) →
      2 * (P - c₀) ≤ C.size)
  ) := by
  sorry
