# emit_hcs_table.py UNIT n T S "op a b;..." OUT
# Writes a proof of `PEqualNP.MetaComplexity.HasCircuitSize n (fun x => (T : ℕ).testBit (tableIndex x)) S`
# (the L-lib "Find a circuit of at most S gates for n-input table T" units) from a fan-in-2 gate list
# (inputs 0..n-1, output = last gate). Checks the table in Python first. Proof layout as merged L_meta_135904.
import sys
uid, n, T, S, gl, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5], sys.argv[6]
gs = [g.split() for g in gl.split(';') if g.strip()]
assert len(gs) <= S
for x in range(1 << n):
    v = [(x >> i) & 1 for i in range(n)]
    for g in gs:
        a = v[int(g[1])]
        v.append(1 - a if g[0] == 'not' else (a & v[int(g[2])] if g[0] == 'and' else a | v[int(g[2])]))
    assert v[-1] == (T >> x) & 1, x
ns = uid.replace('-', '_')
glist = ', '.join('⟨.%s, [%s]⟩' % (g[0], ', '.join(g[1:])) for g in gs)
s = '''import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.%s

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[%s], %d⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.%s

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.%s : (PEqualNP.MetaComplexity.HasCircuitSize %d (fun x : Fin %d → Bool => (%d : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) %d) := by
  exact ⟨PEqualNP.Outside.%s.witness, PEqualNP.Outside.%s.basis, by decide, by decide +kernel⟩
''' % (ns, glist, n + len(gs) - 1, ns, ns, n, n, T, S, ns, ns)
open(out, 'w').write(s); print('ok', len(gs))
