# gen.py TEMPLATE.lean PLANS.json UNITNUM k "op a b;op a b;not a;..." OUT.lean [group]
# Writes a 6x6 value file in the engine of merged V_meta_124972__k13 (template = that file, any k13 one-NOT file of the
# engine).  PLANS.json from plans.py T (k-1).  Gates: wires 0..11 inputs, gate g is wire 12+g, output = last gate.
import sys, json, re
tpl, pj, num, k, gates, out = sys.argv[1:7]
G = int(sys.argv[7]) if len(sys.argv) > 7 else 12
k = int(k); K = k - 1
s = open(tpl).read()
d = json.load(open(pj))
assert d['K'] == K, 'plans level mismatch'
assert all(p[1] is not None for p in d['plans']), 'missing plans'
T = d['T']; P = d['P']
oldns = re.search(r'namespace (PEqualNP\.Outside\.V_meta_\d+__k\d+)', s).group(1)
oldT = re.search(r'hGOAL_eq : enc \(rows2P.map \(fun p => \((\d+) : ℕ\)', s).group(1)
oldK = int(re.search(r'excludes \((\d+) - lost', s).group(1))
assert oldK == K, 'template level differs (only same-k templates supported)'
newns = 'PEqualNP.Outside.V_meta_%s__k%d' % (num, k)

def natexpr(x):
    if x < (1 << 64): return hex(x)
    chunks = []
    while x: chunks.append(x & ((1 << 64) - 1)); x >>= 64
    e = hex(chunks[-1])
    for c in reversed(chunks[:-1]): e = '(Nat.lor (Nat.shiftLeft %s 64) %s)' % (e, hex(c))
    return e

M60 = (1 << P) - 1; P60 = 1 << P; M2 = (1 << (2 * P)) - 1; NG = M2 ^ M60
INP = [int(x) for x in d['INP']]
bigs = [M60, P60, M2, NG] + INP
# 1. bigNat block
lines = s.split('\n')
bi = [i for i, l in enumerate(lines) if l.startswith('def bigNat_')]
newbig = ['def bigNat_%d : Nat := %s' % (i, natexpr(v)) for i, v in enumerate(bigs)]
lines = lines[:bi[0]] + newbig + lines[bi[-1] + 1:]
s = '\n'.join(lines)
s = s.replace(oldns, newns).replace(oldns.split('.')[-1], newns.split('.')[-1])
s = re.sub(r'def P : ℕ := \d+', 'def P : ℕ := %d' % P, s)
# rows2P
pts = [tuple(t) for t, f in d['pairs']] + [tuple(f) for t, f in d['pairs']]
body = ',\n  '.join(','.join('(%d,%d)' % p for p in pts[i:i + 12]) for i in range(0, len(pts), 12))
s = re.sub(r'def rows2P : List \(Fin 6 × Fin 6\) := \[.*?\]\n', 'def rows2P : List (Fin 6 × Fin 6) := [\n  %s]\n' % body, s, flags=re.S)
s = s.replace('(%s : ℕ)' % oldT, '(%d : ℕ)' % T).replace('Nat.testBit %s ' % oldT, 'Nat.testBit %d ' % T)
assert str(T) == oldT or oldT not in s, 'old table left'
# INP2P
s = re.sub(r'def INP2P : List ℕ := \[.*?\]', 'def INP2P : List ℕ := [%s]' % ', '.join('bigNat_%d' % (4 + i) for i in range(len(INP))), s)
# hINP2P_cov uses List.range 12 over the 12 inputs: unchanged (all 12 inputs are in INP for 6x6 tables with both values)
assert len(INP) == 12
# plans
pl = sorted({(p[0], p[1], p[2], p[3]) for p in d['plans']})
pbody = ',\n  '.join('(%d,%d,%d,%d)' % p for p in pl)
s = re.sub(r'def plans : List \(ℕ × ℕ × ℕ × ℕ\) := \[.*?\]\n', 'def plans : List (ℕ × ℕ × ℕ × ℕ) := [\n  %s]\n' % pbody, s, flags=re.S)
# roots in List.sublists order = ascending bitmask
roots = sorted(d['roots'], key=lambda r: sum(1 << i for i in r))
rbody = ',\n  '.join('[%s]' % ', '.join('bigNat_%d' % (4 + i) for i in r) for r in roots)
s = re.sub(r'def ROOTSL : List \(List ℕ\) := \[.*?\]\]\n', 'def ROOTSL : List (List ℕ) := [\n  %s]\n' % rbody, s, flags=re.S)
# groups
gstart = s.index('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem group0')
# templates with split heavy roots (hrN_* sections before group0, e.g. V_meta_125233__k13): drop those sections too
mh = re.search(r'\ndef hr\d+_root ', s)
if mh and mh.start() < gstart: gstart = mh.start() + 1
gend = s.index('theorem roots_no_live')
n = len(roots); starts = list(range(0, n, G))
gl = []
for a in starts:
    gl.append('set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in')
    if a + G < n: gl.append('theorem group%d : ((ROOTSL.drop %d).take %d).all checkRoot = true := by decide +kernel' % (a, a, G))
    else: gl.append('theorem group%d : (ROOTSL.drop %d).all checkRoot = true := by decide +kernel' % (a, a))
gl.append('')
gl.append('theorem roots_checked : ROOTS.all checkRoot = true := by\n  rw [roots_eq]')
if len(starts) == 1:
    gl.append('  exact group0')
else:
    gl.append('  apply all_first ROOTSL checkRoot %d group0' % G)
    for a in starts[1:-1]: gl.append('  apply all_next ROOTSL checkRoot %d %d group%d' % (a, G, a))
    gl.append('  exact group%d' % starts[-1])
s = s[:gstart] + '\n'.join(gl) + '\n' + s[gend:]
# upper circuit
gs = [g.split() for g in gates.split(';') if g.strip()]
assert len(gs) <= k
cl = []
for g in gs:
    if g[0] == 'not': cl.append('⟨.not, [%s]⟩' % g[1])
    else: cl.append('⟨.%s, [%s, %s]⟩' % (g[0], g[1], g[2]))
outw = 12 + len(gs) - 1
circ = '  ⟨[' + ',\n    '.join(cl) + '], %d⟩' % outw
s = re.sub(r'def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit :=\n  ⟨\[.*?\], \d+⟩', 'def upperCircuit : PEqualNP.CircuitLowerBounds.Circuit :=\n' + circ, s, flags=re.S)
s = re.sub(r'rcases hg with rfl(?: \| rfl)* <;>', 'rcases hg with ' + ' | '.join(['rfl'] * len(gs)) + ' <;>', s)
open(out, 'w').write(s)
print('wrote', out, len(s), 'bytes')
