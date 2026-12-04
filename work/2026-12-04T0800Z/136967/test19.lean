import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.T136967x

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [1, 3]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [14, 7]⟩, ⟨.and, [9, 15]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [17, 7]⟩, ⟨.and, [4, 18]⟩, ⟨.or, [2, 7]⟩, ⟨.and, [6, 20]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [0, 1]⟩, ⟨.or, [13, 16]⟩, ⟨.or, [24, 19]⟩, ⟨.or, [25, 21]⟩, ⟨.or, [26, 22]⟩, ⟨.or, [27, 23]⟩], 28⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.T136967x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.T136967x : (¬ (∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => (x 0 && x 1) || (x 0 && x 4) || (x 1 && x 8) || (x 2 && x 5) || (x 2 && x 6) || (x 3 && x 8) || (x 3 && x 9) || (x 4 && x 5) || (x 4 && x 7) || (x 5 && x 8) || (x 6 && x 7) || (x 6 && x 9) || (x 7 && x 9) || (x 8 && x 9)) t → 20 ≤ t)) := by
  intro h
  have h2 := h 19 ⟨PEqualNP.Outside.T136967x.witness, PEqualNP.Outside.T136967x.basis, by decide, by decide +kernel⟩
  omega
