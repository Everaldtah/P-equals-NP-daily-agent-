# c4star.py SKELETON [OUT]: for "Ten-vertex C4-free ...: some fan-in-two AND/OR/NOT circuit uses under B gates" refute units
# (statement ¬ (∀ t, HasCircuitSize n (fun x => (x a && x b) || ...) t → B ≤ t)): parses edges and B, computes the minimum
# vertex cover and the star circuit size E + vc - 1. If star < B, writes the proof file to OUT (star circuit + decide +kernel).
# Otherwise prints "star >= B": the unit asks to beat the star bound (exact synthesis says that never happens on small graphs).
import re, sys, itertools
s = open(sys.argv[1]).read()
m = re.search(r'HasCircuitSize (\d+) \(fun x : Fin \d+ → Bool => (.*?)\) t → (\d+) ≤ t', s, re.S)
n, body, B = int(m.group(1)), m.group(2), int(m.group(3))
E = [(int(a), int(b)) for a, b in re.findall(r'\(x (\d+) && x (\d+)\)', body)]
for k in range(n + 1):
    cov = [S for S in itertools.combinations(range(n), k) if all(a in S or b in S for a, b in E)]
    if cov: break
star = len(E) + k - 1
print('n', n, 'E', len(E), 'vc', k, cov[0], 'star', star, 'B', B)
if star >= B: print('star >= B'); sys.exit(1)
S = cov[0]; left = list(E); gs = []; w = n; outs = []
def add(op, a, b):
    global w
    gs.append((op, a, b)); w += 1; return w - 1
for c in S:
    N = [b if a == c else a for a, b in left if c in (a, b)]
    left = [e for e in left if c not in e]
    if not N: continue
    t = N[0]
    for y in N[1:]: t = add('or', t, y)
    outs.append(add('and', c, t))
o = outs[0]
for y in outs[1:]: o = add('or', o, y)
for x in range(1 << n):
    v = [(x >> i) & 1 for i in range(n)]
    for op, a, b in gs: v.append(v[a] & v[b] if op == 'and' else v[a] | v[b])
    assert v[-1] == int(any(v[a] and v[b] for a, b in E))
assert len(gs) < B
th = re.search(r'theorem (\S+) :', s).group(1); ns = th.split('.')[-1]
glist = ', '.join('⟨.%s, [%d, %d]⟩' % g for g in gs)
head = s[:s.index('theorem ')]
stmt = s[s.index('theorem '):s.index(':= by')]
out = head + '''namespace PEqualNP.Outside.%s

def witness : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[%s], %d⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.%s

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
%s:= by
  intro h
  have h2 := h %d ⟨PEqualNP.Outside.%s.witness, PEqualNP.Outside.%s.basis, by decide, by decide +kernel⟩
  omega
''' % (ns, glist, w - 1, ns, stmt, len(gs), ns, ns)
open(sys.argv[2], 'w').write(out); print('wrote', sys.argv[2], len(gs), 'gates')
