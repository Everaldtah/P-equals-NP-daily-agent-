import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_701 : (
  ¬ (∃ C : ℕ, ∀ (n l g : ℕ) (X Y : Finset (Finset (Fin n))), 1 ≤ n → 1 ≤ g →
    (∀ x ∈ X, x.card = l) → (∀ y ∈ Y, y.card = l + g) → (∀ x ∈ X, ∀ y ∈ Y, ¬ x ⊆ y) →
    ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
      d ≤ C * (g + Nat.log 2 n) ∧
      (∀ t : Fin d, ∀ w : Fin d → Bool,
        (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
          τ x y t = τ x y' t) ∨
        (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
          τ x y t = τ x' y t)) ∧
      ∀ x ∈ X, ∀ y ∈ Y, (x \ y).card = 1 → o (τ x y) ∈ x ∧ o (τ x y) ∉ y)
  ) := by
  sorry
