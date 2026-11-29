import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69797 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 6 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 7507041 (5 * i.val + j.val)) C) := by
  sorry
