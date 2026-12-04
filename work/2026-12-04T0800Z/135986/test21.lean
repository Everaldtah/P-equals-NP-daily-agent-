import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_999135986

open PEqualNP.CircuitLowerBounds

-- A 20-gate circuit with at most one NOT gate found by a search; the proof layout follows the
-- merged proof L_meta_130731 (same repository).
def C0 : Circuit := ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [8, 12]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [6, 16]⟩, ⟨GateOp.or, [0, 2]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [6, 9]⟩, ⟨GateOp.or, [1, 3]⟩, ⟨GateOp.and, [20, 21]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [5, 25]⟩, ⟨GateOp.and, [24, 26]⟩, ⟨GateOp.or, [23, 27]⟩, ⟨GateOp.or, [22, 28]⟩, ⟨GateOp.or, [19, 29]⟩, ⟨GateOp.or, [15, 30]⟩], 31⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel


theorem s0 : C0.size ≤ 21 := by decide

theorem e0 : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17686753863 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_999135986

open PEqualNP.Outside.L_meta_999135986 in
theorem PEqualNP.Outside.L_meta_999135986 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17686753863 (6 * i.val + j.val)) C)) :=
  ⟨C0, m0, r0, s0, e0⟩
