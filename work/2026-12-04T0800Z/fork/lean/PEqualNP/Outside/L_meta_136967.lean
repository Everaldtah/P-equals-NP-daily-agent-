import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

theorem PEqualNP.Outside.L_meta_136967 : (¬ (∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 4) || (x 1 && x 8) || (x 2 && x 5) || (x 2 && x 6) || (x 3 && x 8) || (x 3 && x 9) || (x 4 && x 5) || (x 4 && x 7) || (x 5 && x 8) || (x 6 && x 7) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)) t → 19 ≤ t)) := by
  sorry
