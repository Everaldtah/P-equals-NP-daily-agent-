import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_69942 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9637954 (5 * i.val + j.val)) C) := by
  sorry
