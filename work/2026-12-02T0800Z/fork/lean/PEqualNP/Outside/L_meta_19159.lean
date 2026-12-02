import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_19159 : (¬ (∀ (n s : ℕ) (A : Fin n → Fin n → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit), 3 ≤ n → PEqualNP.MetaComplexity.FanInTwo C → C.size ≤ s → PEqualNP.Represents.Represents A C → PEqualNP.Represents.RepSizeAtMost A (s + (2 * n - 5)))) := by
  sorry
