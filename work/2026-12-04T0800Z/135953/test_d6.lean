import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit

namespace PEqualNP.Outside.L_meta_999135953_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.or, [1, 3]⟩,
    ⟨GateOp.or, [4, 6]⟩,
    ⟨GateOp.or, [0, 7]⟩,
    ⟨GateOp.and, [4, 6]⟩,
    ⟨GateOp.and, [2, 9]⟩,
    ⟨GateOp.or, [5, 9]⟩,
    ⟨GateOp.not, [11]⟩,
    ⟨GateOp.or, [10, 12]⟩,
    ⟨GateOp.and, [8, 13]⟩
  ], 14⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.L_meta_999135953_aux

theorem PEqualNP.Outside.L_meta_999135953 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 C ∧
  C.size = 9 ∧ C.depth 6 ≤ 6 ∧
  ∀ x : Fin 6 → Bool,
    C.eval (List.ofFn x) = (fun x : Fin 6 → Bool => (17347865768673673198 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) x) := by
  exact ⟨PEqualNP.Outside.L_meta_999135953_aux.witness,
    PEqualNP.Outside.L_meta_999135953_aux.h_fan,
    PEqualNP.Outside.L_meta_999135953_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
