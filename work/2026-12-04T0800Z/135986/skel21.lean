import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_999135986 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 21 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 17686753863 (6 * i.val + j.val)) C)) := by
  sorry
