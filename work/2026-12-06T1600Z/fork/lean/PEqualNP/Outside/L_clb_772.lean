import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_772 : (
  ∃ C : ℕ, ∀ (n l g D : ℕ) (f : Finset (Fin n) → Prop) (op sgn : ℕ → ℕ → Prop) (lit : ℕ → ℕ → Fin n)
      (val : ℕ → Finset (Fin n) → ℕ → Prop), 1 ≤ n → 1 ≤ g →
    (∀ s s' : Finset (Fin n), s ⊆ s' → l ≤ s.card → s'.card ≤ l + g → f s → f s') →
    (∀ k : ℕ, ∀ S : Finset (Fin n), ∀ j : ℕ, k ≤ g → 1 ≤ j → j < 2 ^ D →
      (val k S j ↔ ((op k j ∧ val k S (2 * j) ∧ val k S (2 * j + 1)) ∨
        (¬ op k j ∧ (val k S (2 * j) ∨ val k S (2 * j + 1)))))) →
    (∀ k : ℕ, ∀ S : Finset (Fin n), ∀ j : ℕ, k ≤ g → 2 ^ D ≤ j → j < 2 ^ (D + 1) →
      (val k S j ↔ (lit k j ∈ S ↔ sgn k j))) →
    (∀ k : ℕ, ∀ S : Finset (Fin n), k ≤ g → S.card = l + k → (val k S 1 ↔ f S)) →
    ∃ (d : ℕ) (τ : Finset (Fin n) → Finset (Fin n) → Fin d → Bool) (o : (Fin d → Bool) → Fin n),
      d ≤ D + C * (g + Nat.log 2 n) ∧
      (∀ t : Fin d, ∀ w : Fin d → Bool,
        (∀ x y y' : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x y' u = w u) →
          τ x y t = τ x y' t) ∨
        (∀ x x' y : Finset (Fin n), (∀ u < t, τ x y u = w u) → (∀ u < t, τ x' y u = w u) →
          τ x y t = τ x' y t)) ∧
      ∀ x y : Finset (Fin n), x.card = l → y.card = l + g → f x → ¬ f y → (x \ y).card = 1 →
        o (τ x y) ∈ x ∧ o (τ x y) ∉ y
  ) := by
  sorry
