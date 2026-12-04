import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.T17019x

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [1, 11]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [13]⟩, ⟨.and, [3, 14]⟩, ⟨.or, [4, 15]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [8, 12]⟩, ⟨.or, [18, 17]⟩], 19⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.T17019x

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.T17019x : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446738553245149708 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14) := by
  exact ⟨PEqualNP.Outside.T17019x.witness, PEqualNP.Outside.T17019x.basis, by decide, by decide +kernel⟩
