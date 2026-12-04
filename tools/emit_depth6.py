# emit_depth6.py SKELETON "op a b;not a;..." OUT
# For "An optimal k-gate circuit of depth at most d for six-input table T" units (statement: ∃ C, FanInTwo C ∧
# ReadsBack 6 C ∧ C.size = k ∧ C.depth 6 ≤ d ∧ ∀ x, C.eval (List.ofFn x) = ... testBit (tableIndex x)). Layout of merged
# L_meta_135968. Checks size, depth and table in Python first. Statement copied verbatim from the skeleton.
import sys, re
skel, gl, out = sys.argv[1], sys.argv[2], sys.argv[3]
src = open(skel).read()
m = re.search(r'theorem (PEqualNP\.Outside\.(L_\w+)) :(.*?):= by\s*sorry', src, re.S)
full, short, stmt = m.group(1), m.group(2), m.group(3)
k = int(re.search(r'C\.size = (\d+)', stmt).group(1)); d = int(re.search(r'C\.depth 6 ≤ (\d+)', stmt).group(1))
T = int(re.search(r'\((\d+) : ℕ\)\.testBit', stmt).group(1))
gs = [g.split() for g in gl.split(';') if g.strip()]
assert len(gs) == k
dep = [0] * 6
for g in gs: dep.append(1 + max(dep[int(a)] for a in g[1:]))
assert dep[-1] <= d, dep
for x in range(64):
    v = [(x >> i) & 1 for i in range(6)]
    for g in gs:
        a = v[int(g[1])]
        v.append(1 - a if g[0] == 'not' else (a & v[int(g[2])] if g[0] == 'and' else a | v[int(g[2])]))
    assert v[-1] == (T >> x) & 1, x
imports = ''.join(l + '\n' for l in src.splitlines() if l.startswith('import '))
cs = ',\n'.join('    ⟨GateOp.%s, [%s]⟩' % (g[0], ', '.join(g[1:])) for g in gs)
body = f'''{imports}
namespace PEqualNP.Outside.{short}_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
{cs}
  ], {5 + k}⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem h_rb : PEqualNP.MetaComplexity.NestedCover.ReadsBack 6 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

end PEqualNP.Outside.{short}_aux

theorem {full} :{stmt}:= by
  exact ⟨PEqualNP.Outside.{short}_aux.witness,
    PEqualNP.Outside.{short}_aux.h_fan,
    PEqualNP.Outside.{short}_aux.h_rb,
    by decide +kernel, by decide +kernel, by decide +kernel⟩
'''
open(out, 'w').write(body); print('wrote', out, len(gs), 'gates depth', dep[-1])
