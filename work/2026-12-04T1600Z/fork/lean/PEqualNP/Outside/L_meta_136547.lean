import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

theorem PEqualNP.Outside.L_meta_136547 : (¬ (∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 3) || (x 0 && x 7) || (x 1 && x 2) || (x 1 && x 6) || (x 2 && x 9) || (x 3 && x 9) || (x 4 && x 5) || (x 4 && x 9) || (x 5 && x 9) || (x 6 && x 7) || (x 6 && x 8) || (x 7 && x 8) || (x 8 && x 9)) t → 18 ≤ t)) := by
  sorry
