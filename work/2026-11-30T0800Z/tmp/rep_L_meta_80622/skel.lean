import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_80622 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 13009154740 (6 * i.val + j.val)) C) := by
  sorry
