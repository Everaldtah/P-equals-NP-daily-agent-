import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171403 : (
  ∀ (n : ℕ) (f g : (Fin n → Bool) → Bool),
    let Closed : (((Fin n → Bool) → Bool) → Finset (Fin n) → ℕ → ℕ → ℕ → Prop) → Prop := fun S =>
      (∀ i : Fin n, S (fun x => x i) {i} 0 0 1) ∧
      (∀ i : Fin n, S (fun x => !(x i)) {i} 0 1 0) ∧
      (∀ (f₁ f₂ : (Fin n → Bool) → Bool) (V₁ V₂ : Finset (Fin n)) (m₁ m₂ p₁ p₂ q₁ q₂ : ℕ),
        S f₁ V₁ m₁ p₁ q₁ → S f₂ V₂ m₂ p₂ q₂ → Disjoint V₁ V₂ →
        S (fun x => f₁ x && f₂ x) (V₁ ∪ V₂) (m₁ + m₂) (min (p₁ + p₂) (q₁ + q₂ + 1)) (min (q₁ + q₂) (p₁ + p₂ + 1)) ∧
        S (fun x => f₁ x || f₂ x) (V₁ ∪ V₂) (m₁ + m₂) (min (p₁ + p₂) (q₁ + q₂ + 1)) (min (q₁ + q₂) (p₁ + p₂ + 1))) ∧
      (∀ (f₁ f₂ f₃ : (Fin n → Bool) → Bool) (V₁ V₂ V₃ : Finset (Fin n)) (m₁ m₂ m₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℕ),
        S f₁ V₁ m₁ p₁ q₁ → S f₂ V₂ m₂ p₂ q₂ → S f₃ V₃ m₃ p₃ q₃ →
        Disjoint V₁ V₂ → Disjoint V₁ V₃ → Disjoint V₂ V₃ →
        S (fun x => (f₁ x && f₂ x) || (f₁ x && f₃ x) || (f₂ x && f₃ x)) (V₁ ∪ V₂ ∪ V₃) (m₁ + m₂ + m₃ + 1)
          (min (p₁ + p₂ + p₃) (q₁ + q₂ + q₃ + 1)) (min (q₁ + q₂ + q₃) (p₁ + p₂ + p₃ + 1)))
    let Built : ((Fin n → Bool) → Bool) → Finset (Fin n) → ℕ → ℕ → ℕ → Prop :=
      fun g V m p q => ∀ S, Closed S → S g V m p q
    (∃ V m p q W m₂ p₂ q₂, Built f V m p q ∧ Built g W m₂ p₂ q₂ ∧ Disjoint V W) →
    ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize n (fun x => xor (f x) (g x)) s ↔
      ∃ V m p q W m₂ p₂ q₂, Built f V m p q ∧ Built g W m₂ p₂ q₂ ∧ Disjoint V W ∧
        (V.card - 1 + 2 * m + min p q) + (W.card - 1 + 2 * m₂ + min p₂ q₂) + 4 ≤ s
  ) := by
  sorry
