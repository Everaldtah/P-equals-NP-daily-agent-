import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_426 : (∀ (n : ℕ) (p q : Fin n) (g : (Fin n → Bool) → Bool) (s : ℕ), p ≠ q → (∃ x x' : Fin n → Bool, g x ≠ g x') → (∀ x : Fin n → Bool, g (Function.update x p (!(x p))) = g x) → (∀ x : Fin n → Bool, g (Function.update x q (!(x q))) = g x) → (PEqualNP.MetaComplexity.HasCircuitSize n (fun x : Fin n → Bool => (!(x p)) || (x q && g x)) (s + 3) ↔ PEqualNP.MetaComplexity.HasCircuitSize n g s)) := by
  sorry
