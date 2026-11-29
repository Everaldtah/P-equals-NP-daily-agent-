import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_42697 : (¬ (let graph : Nat := 258987200
let a : Nat := 0
let b : Nat := 4
let c : Nat := 1
∃ (C : PEqualNP.CircuitLowerBounds.Circuit) (p q : Fin (10+C.size)),
  PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.output < 10+C.size ∧ C.size ≤ 15 ∧
  ∀ x : Fin 256,
    let bit := fun i : Nat => x.val.testBit i
    let inputs := (List.ofFn (fun i : Fin 8 => bit i.val)) ++ [false,true]
    let cover := ∀ i j : Fin 8, i < j → graph.testBit (j.val*(j.val-1)/2+i.val) = true →
      bit i.val = true ∨ bit j.val = true
    (C.eval inputs = true ↔ cover) ∧
      (cover → (C.wires inputs).getD p.val false = xor (bit a) (bit b) ∧
        (C.wires inputs).getD q.val false = xor (bit b) (bit c)))) := by
  sorry
