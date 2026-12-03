#!/usr/bin/env python3
# Exact-size VALUE file for "The n-input function with table T has an AND/OR/NOT circuit of fan-in two with at most
# VALUE gates, and none smaller" (template: merged V_meta_100071__k9.lean): witness circuit + gate-elimination tree
# (size_ge_add_one/two_of_restrict) whose leaves are small functions proved by LRAT (LinkN2.size_of_unsat2).
# Usage: gefile.py UNIT_NUM n T k "op a b;op a b;..." out.lean LEAF [WORKDIR]
#   gates: and/or a b, not a (wire numbers: inputs 0..n-1, gate j is wire n+j); output = last gate.
#   LEAF: largest leaf arity (3 or 4). Needs cadical in PATH and the fork at ../pequalnp-proofs.
import sys, os, subprocess, functools
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from gelib import B, restrict, const, exact, set_leaf
FORK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'pequalnp-proofs'))
TPL = os.path.join(FORK, 'lean/PEqualNP/Outside/V_meta_100071__k9.lean')
GENNOT = os.path.join(HERE, '..', 'gennot_tt.py')
GENROW = os.path.join(FORK, 'notes/data/lrat-link/genrow.py')

unit, n, T, k = sys.argv[1], int(sys.argv[2]), int(sys.argv[3], 0), int(sys.argv[4])
gates = [g.split() for g in sys.argv[5].split(';') if g.strip()]
out = sys.argv[6]; LEAF = int(sys.argv[7]); WD = sys.argv[8] if len(sys.argv) > 8 else os.path.dirname(os.path.abspath(out))
set_leaf(LEAF)
# GE_PB5="T:val,...": 5-input nodes certified directly by a PB leaf (val checked by pbgen's search when the file is written)
PB5 = {int(a, 0): int(b) for a, b in (x.split(':') for x in os.environ.get('GE_PB5', '').split(',') if x)}
if PB5:
    import gelib
    _orig = gelib.B.__wrapped__
    @functools.lru_cache(None)
    def B(n_, T_):
        if n_ == 5 and T_ in PB5: return (PB5[T_], ('leaf',))
        return _orig(n_, T_)
    gelib.B = B
NS = f'PEqualNP.Outside.V_meta_{unit}__k{k}'

# check the witness
def ev(x):
    w = [(x >> i) & 1 for i in range(n)]
    for g in gates:
        if g[0] == 'not': w.append(1 - w[int(g[1])])
        elif g[0] == 'and': w.append(w[int(g[1])] & w[int(g[2])])
        else: w.append(w[int(g[1])] | w[int(g[2])])
    return w[-1]
assert all(ev(x) == (T >> x) & 1 for x in range(1 << n)), 'witness wrong'
assert len(gates) == k, 'witness size != k'
b, _ = B(n, T)
assert b >= k, f'gate elimination bound {b} < k {k}'

# build the tree
nodes = {}      # (n,T) -> idx
order = []      # list of (n,T)
def nid(m, t):
    if (m, t) not in nodes:
        nodes[(m, t)] = len(nodes); order.append((m, t))
    return nodes[(m, t)]
lowers = {}     # idx -> (value, kind, data)
eqs = []        # (parent, i, c, child)
def build(m, t, need):
    j = nid(m, t)
    if j in lowers: return
    val, mv = B(m, t)
    assert val >= need
    if mv[0] == 'leaf':
        lowers[j] = (val, 'leaf', None); return
    if mv[0] == 'one':
        i, c = mv[1], mv[2]
        tc = restrict(m, t, i, c)
        ch = nid(m - 1, tc); eqs.append((j, i, c, ch))
        build(m - 1, tc, val - 1)
        lowers[j] = (val, 'one', (i, c, ch))
    else:
        i = mv[1]
        t0 = restrict(m, t, i, 0); t1 = restrict(m, t, i, 1)
        c0 = nid(m - 1, t0); c1 = nid(m - 1, t1)
        eqs.append((j, i, 0, c0)); eqs.append((j, i, 1, c1))
        build(m - 1, t0, val - 2); build(m - 1, t1, val - 2)
        lowers[j] = (val, 'two', (i, c0, c1))
build(n, T, k)

tpl = open(TPL, encoding='utf-8').read().split('\n')
s0 = next(i for i, l in enumerate(tpl) if l.startswith('def okOp'))
s1 = next(i for i, l in enumerate(tpl) if l.startswith('theorem upper'))
generic = '\n'.join(tpl[s0:s1])

def hx(m, t): return str(t) if m == n else hex(t)
def ptlit(m, v): return f'(fun k : Fin {m} => ({v} : ℕ).testBit k.val)'

o = []
USE_PB = os.environ.get('GE_PB', '') == '1'
if USE_PB:
    import pbgen
    o.append(pbgen.HEADER)
    o.append(pbgen.generic(NS) + '\n')
else:
    o.append('import PEqualNP.Defs\nimport PEqualNP.Library.LRAT.LinkN2\n')
o.append(f'namespace {NS}')
o.append('open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN\n')
for j, (m, t) in enumerate(order):
    o.append(f'def f_{j} (x : Fin {m} → Bool) : Bool := ({hx(m, t)} : ℕ).testBit (tableIndex x)')
gl = []
for g in gates:
    if g[0] == 'not': gl.append(f'⟨.not, [{g[1]}]⟩')
    else: gl.append(f'⟨.{g[0]}, [{g[1]}, {g[2]}]⟩')
if USE_PB: o.append('def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c')
o.append(f'\ndef witness : Circuit := ⟨[{", ".join(gl)}], {n + len(gates) - 1}⟩')
o.append(generic)
o.append(f'theorem upper : HasCircuitSize {n} f_0 {k} :=\n  ⟨witness, witnessFit, by decide, by decide +kernel⟩\n')
for (p, i, c, ch) in eqs:
    m = order[p][0]
    o.append(f'theorem eq_{p}_{i}_{c} : (fun x : Fin {m - 1} → Bool => f_{p} (insertBit ⟨{i}, by omega⟩ {"true" if c else "false"} x)) = f_{ch} := by\n  funext x\n  revert x\n  decide +kernel')
o.append('')

# leaves
def leafcert(j, m, t, val):
    if val == 0:
        return f'theorem lower_{j} : ∀ t : ℕ, HasCircuitSize {m} f_{j} t → 0 ≤ t := fun t _ => Nat.zero_le t\n'
    ess = all(restrict(m, t, i, 0) != restrict(m, t, i, 1) for i in range(m))
    if USE_PB and ess:
        return pbgen.leaf(m, t, val, f'Lf{j}') + f'\ntheorem lower_{j} : ∀ t : ℕ, HasCircuitSize {m} f_{j} t → {val} ≤ t := PB.Lf{j}.lower\n'
    s = val - 1
    base = os.path.join(WD, f'leaf_{m}_{t:x}_{s}')
    if not os.path.exists(base + '.lean'):
        r = subprocess.run([sys.executable, GENNOT, str(m), str(s), str(t), base + '.cnf'], capture_output=True, text=True, check=True)
        rows = r.stderr.split('rows [')[1].split(']')[0].replace(' ', '')
        res = subprocess.run(['cadical', '-q', '--unsat', '--lrat', '--no-binary', base + '.cnf', base + '.lrat'], capture_output=True, text=True)
        assert res.returncode == 20, f'leaf {m} {t:x} size {s} not UNSAT'
        subprocess.run([sys.executable, GENROW, base + '.cnf', base + '.lrat', base + '.lean', f'Leaf{j}', str(m), str(s), rows,
                        f'({t} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)', '--not', '--seg', '400000'], check=True)
    txt = open(base + '.lean', encoding='utf-8').read()
    import re
    txt = re.sub(r'namespace \S+', f'namespace Leaf{j}', txt, count=1)
    txt = re.sub(r'end \S+\s*$', f'end Leaf{j}\n', txt)
    lines = [l for l in txt.split('\n') if not l.startswith('import ') and not l.startswith('set_option ')]
    lines = [re.sub(r'^(\d{21,})(,|\])?$', lambda mm: hex(int(mm.group(1))) + (mm.group(2) or ''), l) for l in lines]
    txt = '\n'.join(lines)
    txt = re.sub(r'/-!.*?-/', '', txt, flags=re.S)
    txt = re.sub(r'/--.*?-/', '', txt, flags=re.S)
    txt = txt.replace('theorem unsat', 'set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\ntheorem unsat')
    txt = txt.replace('theorem seg', 'set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\ntheorem seg')
    txt = txt.replace('theorem lower', 'set_option maxRecDepth 1000000 in\nset_option maxHeartbeats 0 in\ntheorem lower')
    return txt + f'\ntheorem lower_{j} : ∀ t : ℕ, HasCircuitSize {m} f_{j} t → {val} ≤ t := Leaf{j}.lower\n'

def emit(j):
    m, t = order[j]
    val, kind, d = lowers[j]
    if kind == 'leaf':
        o.append(leafcert(j, m, t, val)); return
    if kind == 'one':
        i, c, ch = d
        emit_once(ch)
        tc = order[ch][1]
        T0 = restrict(m, t, i, 0); T1 = restrict(m, t, i, 1)
        x = next(q for q in range(1 << (m - 1)) if (T0 >> q) & 1 != (T1 >> q) & 1)
        a = next(q for q in range(1 << (m - 1)) if not (tc >> q) & 1); bq = next(q for q in range(1 << (m - 1)) if (tc >> q) & 1)
        cv = lowers[ch][0]
        o.append(f'theorem lower_{j} : ∀ t : ℕ, HasCircuitSize {m} f_{j} t → {val} ≤ t :=\n'
                 f'  size_ge_add_one_of_restrict f_{j} ⟨{i}, by omega⟩ {"true" if c else "false"}\n'
                 f'    ⟨{ptlit(m - 1, x)}, by decide⟩\n'
                 f'    ⟨{ptlit(m - 1, a)}, {ptlit(m - 1, bq)}, by decide⟩\n'
                 f'    {val - 1} (by rw [eq_{j}_{i}_{c}]; exact fun t h => le_trans (by decide) (lower_{ch} t h))')
    else:
        i, c0, c1 = d
        emit_once(c0); emit_once(c1)
        T0 = restrict(m, t, i, 0); T1 = restrict(m, t, i, 1)
        x = next(q for q in range(1 << (m - 1)) if (T0 >> q) & 1 != (T1 >> q) & 1)
        def pr(tc):
            a = next(q for q in range(1 << (m - 1)) if not (tc >> q) & 1); bq = next(q for q in range(1 << (m - 1)) if (tc >> q) & 1)
            return f'⟨{ptlit(m - 1, a)}, {ptlit(m - 1, bq)}, by decide⟩'
        o.append(f'theorem lower_{j} : ∀ t : ℕ, HasCircuitSize {m} f_{j} t → {val} ≤ t :=\n'
                 f'  size_ge_add_two_of_restrict f_{j} ⟨{i}, by omega⟩\n'
                 f'    ⟨{ptlit(m - 1, x)}, by decide⟩\n'
                 f'    {pr(T0)}\n    {pr(T1)}\n'
                 f'    {val - 2} (by rw [eq_{j}_{i}_0]; exact fun t h => le_trans (by decide) (lower_{c0} t h))\n'
                 f'    (by rw [eq_{j}_{i}_1]; exact fun t h => le_trans (by decide) (lower_{c1} t h))')
done = set()
def emit_once(j):
    if j in done: return
    done.add(j); emit(j)
emit_once(0)
o.append(f'\nend {NS}\n')
stmt = f'(fun x : Fin {n} → Bool => ({T} : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))'
o.append(f'theorem {NS} :\n  PEqualNP.MetaComplexity.HasCircuitSize {n} {stmt} {k} ∧\n'
         f'  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize {n} {stmt} t → {k} ≤ t :=\n'
         f'  ⟨{NS}.upper, fun t h => le_trans (by decide) ({NS}.lower_0 t h)⟩\n')
open(out, 'w', encoding='utf-8').write('\n'.join(o))
print('wrote', out, os.path.getsize(out), 'bytes;', len(order), 'nodes')
