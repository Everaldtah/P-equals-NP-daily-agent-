# topo_sat.py T S [MAXNOT] : harvest S-gate circuits from merged 6x6 files (ReadsBack 12) in the fork, keep their DAG
# shape (which gate reads which gate, NOT positions), free the input leaves (any of r0..r5,c0..c5) and the AND/OR ops,
# and solve a small SAT per distinct shape for table T. Prints "SAT gates" (wires 12+) for the first hit.
import sys, re, glob, os, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc
T, S = int(sys.argv[1]), int(sys.argv[2])
MAXNOT = int(sys.argv[3]) if len(sys.argv) > 3 else 99
FREE = int(os.environ.get('FREE', '0'))  # last FREE gates fully free (operands any earlier wire, op and/or/not)
HS = int(os.environ.get('HS', str(S)))  # harvest HS-gate circuits; S-HS extra free gates are appended
N = 12
D = '/home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs/lean/PEqualNP/Outside'
shapes = {}
for f in glob.glob(D + '/*.lean'):
    s = open(f, errors='ignore').read()
    if 'ReadsBack 12' not in s: continue
    for m in re.finditer(r'⟨\[((?:\s*⟨\.(?:and|or|not), \[\d+(?:, \d+)?\]⟩,?)+)\s*\], (\d+)⟩', s):
        gs = re.findall(r'⟨\.(and|or|not), \[(\d+)(?:, (\d+))?\]⟩', m.group(1))
        if len(gs) != HS or int(m.group(2)) != N + HS - 1: continue
        sh = []
        for o, a, b in gs:
            ins = [int(a)] + ([int(b)] if b else [])
            sh.append(('not' if o == 'not' else 'bin', tuple(x if x >= N else -1 for x in ins)))
        sh = sh[:len(sh) - FREE] + [('free', (-2, -2))] * (FREE + S - HS)
        shapes.setdefault(tuple(sh), os.path.basename(f))
print('shapes', len(shapes), flush=True)
pts = []; tv = []
for i in range(6):
    for j in range(6):
        pts.append([1 if k == i else 0 for k in range(6)] + [1 if k == j else 0 for k in range(6)]); tv.append((T >> (6 * i + j)) & 1)
P = 36
def solve(sh):
    cnt = [0]
    def nv(): cnt[0] += 1; return cnt[0]
    cl = []
    val = {(N + g, p): nv() for g in range(len(sh)) for p in range(P)}
    leafsel = {}; isand = {}
    def operand(g, k, src, p, cache={}):
        pass
    plan = []
    for g, (kind, ins) in enumerate(sh):
        ops = []
        if kind == 'free':
            w = N + g
            for k in range(2):
                sel = [nv() for _ in range(w)]; cl.append(sel)
                for i in range(w):
                    for j in range(i): cl.append([-sel[i], -sel[j]])
                ops.append(('f', sel))
            isand[g] = nv(); isnot = nv(); leafsel[g, 'not'] = isnot
            cl.append([-isnot, -isand[g]])
            plan.append((kind, ops)); continue
        for k, x in enumerate(ins):
            if x >= N: ops.append(('w', x))
            else:
                sel = [nv() for _ in range(N)]; leafsel[g, k] = sel
                cl.append(sel)
                for i in range(N):
                    for j in range(i): cl.append([-sel[i], -sel[j]])
                ops.append(('l', sel))
        if kind == 'bin': isand[g] = nv()
        plan.append((kind, ops))
    for g, (kind, ops) in enumerate(plan):
        w = N + g
        for p in range(P):
            lits = []
            for t, x in ops:
                if t == 'w': lits.append(val[x, p])
                elif t == 'f':
                    a = nv()
                    for i in range(len(x)):
                        if i < N: cl.append([-x[i], a if pts[p][i] else -a])
                        else: cl.append([-x[i], -val[i, p], a]); cl.append([-x[i], val[i, p], -a])
                    lits.append(a)
                else:
                    a = nv()
                    for i in range(N): cl.append([-x[i], a if pts[p][i] else -a])
                    lits.append(a)
            v = val[w, p]
            if kind == 'not':
                x = lits[0]; cl += [[x, v], [-x, -v]]
            elif kind == 'free':
                x, y = lits; an = isand[g]; nt = leafsel[g, 'not']
                cl += [[nt, -an, -x, -y, v], [nt, -an, x, -v], [nt, -an, y, -v], [nt, an, x, y, -v], [nt, an, -x, v], [nt, an, -y, v],
                       [-nt, x, v], [-nt, -x, -v]]
            else:
                x, y = lits if len(lits) == 2 else (lits[0], lits[0])
                an = isand[g]
                cl += [[-an, -x, -y, v], [-an, x, -v], [-an, y, -v], [an, x, y, -v], [an, -x, v], [an, -y, v]]
    out = N + len(sh) - 1
    for p in range(P): cl.append([val[out, p] if tv[p] else -val[out, p]])
    with Solver(name='cadical153', bootstrap_with=cl) as s:
        if not s.solve(): return None
        M = set(x for x in s.get_model() if x > 0)
    res = []
    for g, (kind, ops) in enumerate(plan):
        names = []
        for k, (t, x) in enumerate(ops):
            names.append(x if t == 'w' else [i for i in range(len(x)) if x[i] in M][0])
        if kind == 'not' or (kind == 'free' and leafsel[g, 'not'] in M): res.append('not %d' % names[0])
        else:
            o = 'and' if isand[g] in M else 'or'
            res.append('%s %d %d' % (o, names[0], names[-1]))
    return ';'.join(res)
def check(gl):
    for p in range(P):
        wv = list(pts[p])
        for g in gl.split(';'):
            t = g.split()
            if t[0] == 'not': wv.append(1 - wv[int(t[1])])
            else:
                a, b = wv[int(t[1])], wv[int(t[2])]; wv.append(a & b if t[0] == 'and' else a | b)
        if wv[-1] != tv[p]: return False
    return True
n = 0
for sh, src in shapes.items():
    if sum(1 for k, _ in sh if k == 'not') > MAXNOT: continue
    n += 1
    r = solve(sh)
    if r:
        print('from', src, 'verified', check(r)); print('SAT ' + r, flush=True); sys.exit(0)
print('NOTFOUND after', n, 'shapes')
