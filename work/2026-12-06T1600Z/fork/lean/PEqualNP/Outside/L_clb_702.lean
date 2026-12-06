import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_702 : (
  ¬ (∃ C : ℕ, ∀ (m l g : ℕ), 2 ≤ m → m ≤ l → 1 ≤ g → l + g ≤ m ^ 2 →
    ∃ (d : ℕ) (τ : Finset (Fin m × Fin m) → Finset (Fin m × Fin m) → Fin d → Bool)
      (o : (Fin d → Bool) → Fin m × Fin m),
      d ≤ C * (g + (Nat.log 2 m) ^ 2) ∧
      (∀ t : Fin d, ∀ w : Fin d → Bool,
        (∀ x y y' : Finset (Fin m × Fin m), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
          τ x y t = τ x y' t) ∨
        (∀ x x' y : Finset (Fin m × Fin m), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
          τ x y t = τ x' y t)) ∧
      ∀ x y : Finset (Fin m × Fin m), x.card = l → y.card = l + g →
        (∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, (i, σ i) ∈ x) →
        ¬ (∃ σ : Equiv.Perm (Fin m), ∀ i : Fin m, (i, σ i) ∈ y) →
        (x \ y).card = 1 → o (τ x y) ∈ x ∧ o (τ x y) ∉ y)
  ) := by
  sorry
