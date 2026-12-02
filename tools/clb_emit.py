# clb_emit.py UNITNUM MASK K "<SAT list from promise_sat JOINT=1>" JWIRE out.lean
# Positive L-clb unit (4x4 table MASK and its complement on one monotone circuit of <= K gates), in the merged L_clb_183 format.
import sys,ast
num,mask,K,gl,j,out=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),ast.literal_eval(sys.argv[4]),int(sys.argv[5]),sys.argv[6]
N=8; G=len(gl); assert G<=K
gs=',\n      '.join('⟨.%s, [%d, %d]⟩'%(o,a,b) for o,a,b in gl)
st='(∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ %d ∧ C.output < 8 + C.size ∧ ∃ j : ℕ, j < 8 + C.size ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => (%d : ℕ).testBit (4 * u.val + v.val)) C ∧ PEqualNP.Represents.Represents (fun u v : Fin 4 => !((%d : ℕ).testBit (4 * u.val + v.val))) { C with output := j })'%(K,mask,mask)
txt='''import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_clb_%s : %s := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[%s], %d⟩
  refine ⟨C, ?_, by decide, by decide, %d, by decide, by decide, by decide⟩
  intro g hg
  simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with %s <;>
    exact ⟨by simp, by decide⟩
'''%(num,st,gs,N+G-1,j,' | '.join(['rfl']*G))
open(out,'w').write(txt); print('wrote',out)
