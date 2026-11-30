import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_115314 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => Nat.testBit 312248687857232732670311404507597170688 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 7 → Bool, C.eval (List.ofFn x) = Nat.testBit 312248687857232732670311404507597170688 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)) := by
  sorry
