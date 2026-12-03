import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexityLgpMono
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents
import PEqualNP.Defs.NotBracket

namespace PEqualNP.Outside.L_meta_134170

open PEqualNP.CircuitLowerBounds

-- A 16-gate circuit with at most one NOT gate found by a search; the proof layout follows the
-- merged proof L_meta_130731 (same repository).
def C0 : Circuit := ⟨[⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.or, [0, 6]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [9, 13]⟩, ⟨GateOp.or, [19, 20]⟩, ⟨GateOp.or, [6, 20]⟩, ⟨GateOp.and, [21, 22]⟩, ⟨GateOp.or, [18, 24]⟩, ⟨GateOp.and, [5, 23]⟩, ⟨GateOp.or, [25, 26]⟩], 27⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem n0 : PEqualNP.NotBracket.notCount C0 ≤ 1 := by decide

theorem s0 : C0.size ≤ 16 := by decide

theorem e0 : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7677270100 (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.L_meta_134170

open PEqualNP.Outside.L_meta_134170 in
theorem PEqualNP.Outside.L_meta_134170 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 7677270100 (6 * i.val + j.val)) C)) :=
  ⟨C0, m0, r0, n0, s0, e0⟩
