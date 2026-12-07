# SAT: read-once branching program with 3 roots (states T_k: b_k=c_k=d_k=0) over vars b,c,d x holes 1..3,
# sinks = Pb,Pc,Pd + 9 hole axioms; N internal nodes (roots are nodes 0,1,2). usage: tbp.py N [solver]
import sys, itertools, time
from pysat.solvers import Solver
N = int(sys.argv[1]); SOLV = sys.argv[2] if len(sys.argv) > 2 else 'cadical153'
P = 3; H = 3; nv = 9; var = lambda i, k: i * H + k
AX = []
for i in range(P): AX.append([(var(i, k), 1) for k in range(H)])
for k in range(H):
    for i in range(P):
        for j in range(i + 1, P): AX.append([(var(i, k), 0), (var(j, k), 0)])
A = len(AX)
def fals(p, a): return all(((p >> v) & 1) != s for v, s in AX[a])
cnt = [0]
def new():
    cnt[0] += 1; return cnt[0]
S = Solver(name=SOLV)
add = S.add_clause
def amo(xs):
    for a, b in itertools.combinations(xs, 2): add([-a, -b])
FORMS = [1 << j for j in range(nv)]
for i in range(P):
    for k in range(H):
        for l in range(k + 1, H): FORMS.append((1 << var(i, k)) | (1 << var(i, l)))
for k in range(H):
    for i in range(P):
        for j in range(i + 1, P): FORMS.append((1 << var(i, k)) | (1 << var(j, k)))
for i in range(P): FORMS.append(sum(1 << var(i, k) for k in range(H)))
for k in range(H): FORMS.append(sum(1 << var(i, k) for i in range(P)))
NF = len(FORMS); FI = {f: t for t, f in enumerate(FORMS)}
q = [[new() for j in range(NF)] for v in range(N)]
T = lambda v: list(range(3 * (v // 3 + 1), N)) + [N + a for a in range(A)]
c = [[{t: new() for t in T(v)} for b in range(2)] for v in range(N)]
anc = [[new() for j in range(NF)] for v in range(N)]
for v in range(N):
    add(q[v]); amo(q[v])
    for b in range(2): add(list(c[v][b].values())); amo(list(c[v][b].values()))
    for j in range(NF): add([-anc[v][j], -q[v][j]])
    for t in T(v): add([-c[v][0][t], -c[v][1][t]])
for k in range(3):
    for i in range(P): add([anc[k][var(i, k)]])
for u in range(N):
    for t in T(u):
        if t >= N: continue
        for b in range(2):
            for j in range(NF):
                add([-c[u][b][t], -q[u][j], anc[t][j]]); add([-c[u][b][t], -anc[u][j], anc[t][j]])
assert N % 3 == 0
rotv0 = lambda j, r: (j // H) * H + (j % H + r) % H
def rotv(f, r): return FI[sum(1 << rotv0(j, r) for j in range(nv) if (FORMS[f] >> j) & 1)]
hid = {}
for a in range(P, A):
    (x, _), (y, _) = AX[a]; hid[(x, y)] = a
def rott(t, r):
    if t < N: return (t // 3) * 3 + (t % 3 + r) % 3
    a = t - N
    if a < P: return t
    (x, _), (y, _) = AX[a]; return N + hid[(rotv0(x, r), rotv0(y, r))]
for v in range(N):
    o, r = divmod(v, 3)
    if r == 0: continue
    for j in range(NF):
        add([-q[3 * o][j], q[v][rotv(j, r)]]); add([q[3 * o][j], -q[v][rotv(j, r)]])
    for b in range(2):
        for t in T(3 * o):
            add([-c[3 * o][b][t], c[v][b][rott(t, r)]]); add([c[3 * o][b][t], -c[v][b][rott(t, r)]])
for t in range(3, N): add([c[u][b][t] for u in range(t) for b in range(2) if t in c[u][b]])
NP = 1 << nv
par = lambda x: bin(x).count('1') & 1
r = [[new() for v in range(N)] for p in range(NP)]
for k in range(3):
    rk = sum(1 << var(i, k) for i in range(P))
    for p in range(NP):
        if not (p & rk): add([r[p][k]])
for p in range(NP):
    val = [new() for v in range(N)]
    for v in range(N):
        ones = [q[v][j] for j in range(NF) if par(p & FORMS[j])]; zeros = [q[v][j] for j in range(NF) if not par(p & FORMS[j])]
        add([-val[v]] + ones)
        for z in zeros: add([-val[v], -z])
        for o in ones: add([val[v], -o])
        for t in T(v):
            for b in range(2):
                lit = val[v] if b == 0 else -val[v]
                if t < N: add([-r[p][v], lit, -c[v][b][t], r[p][t]])
                elif not fals(p, t - N): add([-r[p][v], lit, -c[v][b][t]])
npts = NP
def hull_new(Z):
    Z = list(Z); z0 = Z[0]; basis = {}  # pivot bit -> (vector, set of Z indices)
    for zi, z in enumerate(Z[1:], 1):
        x = z ^ z0; used = {zi}
        while x:
            hb = x.bit_length() - 1
            if hb in basis: x ^= basis[hb][0]; used ^= basis[hb][1]
            else: basis[hb] = (x, used); break
    # enumerate span
    out = {}
    items = list(basis.values())
    for mask in range(1 << len(items)):
        x = 0; used = set()
        for t, (bv, us) in enumerate(items):
            if mask >> t & 1: x ^= bv; used ^= us
        pt_ = x ^ z0
        out[pt_] = [Z[0]] + [Z[u] for u in used]
    return out
t0 = time.time()
it = 0
while True:
    it += 1
    ok = S.solve()
    print('iter', it, ok, f'{time.time()-t0:.0f}s', flush=True)
    if not ok: break
    M = set(z for z in S.get_model() if z > 0)
    Q = [[j for j in range(NF) if q[v][j] in M][0] for v in range(N)]
    CH = [[[t for t in T(v) if c[v][b][t] in M][0] for b in range(2)] for v in range(N)]
    Zs = [set() for v in range(N)]
    for k in range(3):
        rk = sum(1 << var(i, k) for i in range(P)); Zs[k] |= {p for p in range(NP) if not p & rk}
    bad = 0
    for v in range(N):
        if not Zs[v]: continue
        H_ = hull_new(Zs[v])
        for x, W in H_.items():
            if x not in Zs[v]:
                bad += 1
                for u in range(N): add([-r[w][u] for w in set(W)] + [r[x][u]])
        Zs[v] = set(H_)
        for p in Zs[v]:
            b = par(p & FORMS[Q[v]]); t = CH[v][b]
            if t < N: Zs[t].add(p)
    viol = 0
    for v in range(N):
        for p in Zs[v]:
            b = par(p & FORMS[Q[v]]); t = CH[v][b]
            if t >= N and not fals(p, t - N): viol += 1
    print('  closure clauses added for', bad, 'points; sink violations', viol, flush=True)
    if viol == 0: break
print('N', N, 'pts', npts, 'SAT' if ok else 'UNSAT', f'{time.time()-t0:.0f}s', flush=True)
if ok:
    M = set(z for z in S.get_model() if z > 0)
    nm = lambda v: 'bcd'[v // H] + str(v % H + 1)
    sk = ['Pb', 'Pc', 'Pd'] + ['H%d%s%s' % (k + 1, 'bcd'[i], 'bcd'[j]) for k in range(H) for i in range(P) for j in range(i + 1, P)]
    def tn(t): return 'n%d' % t if t < N else sk[t - N]
    for v in range(N):
        j = [j for j in range(NF) if q[v][j] in M][0]
        ch = [[t for t in T(v) if c[v][b][t] in M][0] for b in range(2)]
        print('n%d: %s? 0->%s 1->%s' % (v, '+'.join(nm(x) for x in range(nv) if FORMS[j] >> x & 1), tn(ch[0]), tn(ch[1])))
