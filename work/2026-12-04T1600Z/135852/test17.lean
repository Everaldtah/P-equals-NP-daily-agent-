import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.L_meta_135852

open PEqualNP.CircuitLowerBounds

-- A 17-gate circuit with at most one NOT gate found by a search; the proof layout follows the
-- merged proof L_meta_130731 (same repository).
def C0 : Circuit := ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [12, 5]⟩, ⟨GateOp.not, [13]⟩, ⟨GateOp.and, [6, 13]⟩, ⟨GateOp.or, [10, 11]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.and, [9, 12]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [20, 2]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [21, 22]⟩, ⟨GateOp.or, [0, 5]⟩, ⟨GateOp.and, [24, 7]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [26, 23]⟩, ⟨GateOp.or, [27, 25]⟩], 28⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel


theorem s0 : C0.size ≤ 17 := by decide

theorem e0 : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4106408566 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_135852

open PEqualNP.Outside.L_meta_135852 in
theorem PEqualNP.Outside.L_meta_135852 : (
  (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo C ∧
    PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
    C.size ≤ 17 ∧
    PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 4106408566 (6 * i.val + j.val)) C)
  ) :=
  ⟨C0, m0, r0, s0, e0⟩
