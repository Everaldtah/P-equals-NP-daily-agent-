import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149292

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit := ⟨[⟨GateOp.or, [5, 1]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [9, 4]⟩], 10⟩

lemma correct : ∀ x : Fin 6 → Bool,
    circ.eval (List.ofFn x) = (18446556061516134144 : ℕ).testBit (tableIndex x) := by
  decide

end PEqualNP.Outside.L_meta_149292
