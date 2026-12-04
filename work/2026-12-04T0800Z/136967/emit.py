# emit.py "op a b;..." OUT : writes the L_meta_136967 refute file from a gate list (wires 0..9 inputs, output = last gate)
import sys
gs=[g.split() for g in sys.argv[1].split(';') if g.strip()]
E=[(0,1),(0,4),(1,8),(2,5),(2,6),(3,8),(3,9),(4,5),(4,7),(5,8),(6,7),(6,9),(7,9),(8,9)]
# check in python
for x in range(1024):
    v=[(x>>i)&1 for i in range(10)]
    for g in gs:
        a=v[int(g[1])]
        v.append(1-a if g[0]=='not' else (a&v[int(g[2])] if g[0]=='and' else a|v[int(g[2])]))
    assert v[-1]==int(any(v[a] and v[b] for a,b in E)), x
n=len(gs); out=10+n-1
gl=', '.join('⟨.%s, [%s]⟩'%(g[0],', '.join(g[1:])) for g in gs)
f=' || '.join('(x %d && x %d)'%e for e in E)
s='''import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity

namespace PEqualNP.Outside.L_meta_136967

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[%s], %d⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_136967

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_136967 : (¬ (∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 10 (fun x : Fin 10 → Bool => %s) t → 19 ≤ t)) := by
  intro h
  have h2 := h %d ⟨PEqualNP.Outside.L_meta_136967.witness, PEqualNP.Outside.L_meta_136967.basis, by decide, by decide +kernel⟩
  omega
'''%(gl,out,f,n)
open(sys.argv[2],'w').write(s); print('ok',n)
