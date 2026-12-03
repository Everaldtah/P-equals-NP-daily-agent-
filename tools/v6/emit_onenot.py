#!/usr/bin/env python3
# emit_onenot.py SKELETON "op a b;op a b;not a;..." OUT
# Positive "Find a circuit of at most k gates for six-by-six table T with at most one NOT gate" units
# (statement: ∃ C, FanInTwo C ∧ ReadsBack 12 C ∧ notCount C ≤ 1 ∧ C.size ≤ k ∧ Represents (...) C).
# Layout copied from the merged L_meta_130731.lean. Wires 0..11 are inputs (rows 0-5, cols 6-11), gate g is wire 12+g,
# output = last gate. The statement is copied verbatim from the skeleton (only `by sorry` is replaced).
import sys, re
skel, gl, out = sys.argv[1], sys.argv[2], sys.argv[3]
src = open(skel).read()
m = re.search(r'theorem (PEqualNP\.Outside\.(L_meta_\d+)) :(.*?):= by\s*sorry', src, re.S)
assert m, 'skeleton not recognised'
full, short, stmt = m.group(1), m.group(2), m.group(3)
imports = ''.join(l + '\n' for l in src.splitlines() if l.startswith('import '))
k = int(re.search(r'C\.size ≤ (\d+)', stmt).group(1))
T = re.search(r'Nat\.testBit (\d+)', stmt).group(1)
gates = []
for g in gl.split(';'):
    g = g.split()
    if not g: continue
    op = g[0]; args = [int(a) for a in g[1:]]
    if op == 'not': args = args[:1]
    gates.append((op, args))
assert len(gates) <= k, (len(gates), k)
assert sum(op == 'not' for op, _ in gates) <= 1
for i, (op, args) in enumerate(gates): assert all(a < 12 + i for a in args)
# check the table on the 36 points
for i in range(6):
    for j in range(6):
        w = [int(t == i) for t in range(6)] + [int(t == j) for t in range(6)]
        for op, a in gates:
            if op == 'and': w.append(w[a[0]] & w[a[1]])
            elif op == 'or': w.append(w[a[0]] | w[a[1]])
            else: w.append(1 - w[a[0]])
        assert w[-1] == (int(T) >> (6 * i + j)) & 1, ('wrong at', i, j)
OPN = {'and': 'GateOp.and', 'or': 'GateOp.or', 'not': 'GateOp.not'}
cs = ', '.join('⟨%s, [%s]⟩' % (OPN[op], ', '.join(map(str, a))) for op, a in gates)
n = len(gates)
body = f'''{imports}
namespace PEqualNP.Outside.{short}

open PEqualNP.CircuitLowerBounds

-- A {n}-gate circuit with at most one NOT gate found by a search; the proof layout follows the
-- merged proof L_meta_130731 (same repository).
def C0 : Circuit := ⟨[{cs}], {11 + n}⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C0 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem n0 : PEqualNP.NotBracket.notCount C0 ≤ 1 := by decide

theorem s0 : C0.size ≤ {k} := by decide

theorem e0 : PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit {T} (6 * i.val + j.val)) C0 := by
  decide +kernel

end PEqualNP.Outside.{short}

open PEqualNP.Outside.{short} in
theorem {full} :{stmt}:=
  ⟨C0, m0, r0, n0, s0, e0⟩
'''
# the statement may be wrapped in extra parentheses: the anonymous constructor still elaborates through them
open(out, 'w').write(body)
print('wrote', out, n, 'gates')
