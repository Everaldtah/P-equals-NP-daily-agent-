import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_93711 : (¬ (∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (o : ℕ → ℕ), PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ 8 ∧ ∀ n : ℕ, 2 ≤ n → n ≤ 4 → (∃ T : Set ℕ, o n ∈ T ∧ ∀ w ∈ T, (w < 8 → w < n ∨ (4 ≤ w ∧ w < 4 + n)) ∧ (8 ≤ w → ∀ g ∈ C.gates[w - 8]?, ∀ i ∈ g.inputs, i < w → i ∈ T)) ∧ ∀ u v : Fin 4, u.val < n → v.val < n → (C.wires (PEqualNP.Represents.oneEach u v)).getD (o n) false = xor (decide (u.val = 0)) (decide (v.val = 0)))) := by
  sorry
