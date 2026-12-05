import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149292

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def circ : Circuit := ⟨[⟨GateOp.or, [5, 1]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.or, [9, 4]⟩], 10⟩

def okOp : GateOp → Bool
  | GateOp.and => true
  | GateOp.or => true
  | GateOp.not => true
  | _ => false

lemma okOp_mem (o : GateOp) (h : okOp o = true) :
    o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) := by
  cases o <;> simp_all [okOp]

lemma all_ok : ∀ g ∈ circ.gates, okOp g.op = true ∧ g.inputs.length ≤ 2 := by
  decide

lemma fan : FanInTwo circ := fun g hg => ⟨okOp_mem _ (all_ok g hg).1, (all_ok g hg).2⟩

lemma size_le : circ.size ≤ 5 := by
  decide

lemma correct : ∀ x : Fin 6 → Bool,
    circ.eval (List.ofFn x) = (18446556061516134144 : ℕ).testBit (tableIndex x) := by
  decide

end PEqualNP.Outside.L_meta_149292

theorem PEqualNP.Outside.L_meta_149292 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556061516134144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 :=
  ⟨PEqualNP.Outside.L_meta_149292.circ, PEqualNP.Outside.L_meta_149292.fan,
    PEqualNP.Outside.L_meta_149292.size_le, PEqualNP.Outside.L_meta_149292.correct⟩
