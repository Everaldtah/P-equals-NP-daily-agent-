# exact SAT: plain resolution derivation of the three clauses T_k = b_k ∨ c_k ∨ d_k (or subclauses)
# from Pb,Pc,Pd and the 9 hole axioms among b,c,d, with L resolution steps.  usage: tpart.py L [solver]
import sys, itertools, time
from pysat.solvers import Solver
L = int(sys.argv[1]); SOLV = sys.argv[2] if len(sys.argv) > 2 else 'cadical153'
P = 3; H = 3; nv = P * H
var = lambda i, k: i * H + k
AX = []
for i in range(P): AX.append(({var(i, k) for k in range(H)}, set()))
for k in range(H):
    for i in range(P):
        for j in range(i + 1, P): AX.append((set(), {var(i, k), var(j, k)}))
A = len(AX); NL = A + L
cnt = [0]
def new():
    cnt[0] += 1; return cnt[0]
S = Solver(name=SOLV)
def add(c): S.add_clause(c)
def amo(xs):
    for a, b in itertools.combinations(xs, 2): add([-a, -b])
p = [[new() for v in range(nv)] for i in range(NL)]
n = [[new() for v in range(nv)] for i in range(NL)]
for i in range(A):
    for v in range(nv):
        add([p[i][v] if v in AX[i][0] else -p[i][v]]); add([n[i][v] if v in AX[i][1] else -n[i][v]])
sel = {}
for i in range(A, NL):
    a = [new() for j in range(i)]; b = [new() for j in range(i)]; x = [new() for v in range(nv)]
    sel[i] = (a, b, x)
    add(a); amo(a); add(b); amo(b); add(x); amo(x)
    PA = [new() for v in range(nv)]; NA = [new() for v in range(nv)]; PB = [new() for v in range(nv)]; NB = [new() for v in range(nv)]
    for j in range(i):
        add([-a[j], -b[j]])
        for v in range(nv):
            for (Y, Z) in ((PA, p), (NA, n)):
                add([-a[j], -Y[v], Z[j][v]]); add([-a[j], Y[v], -Z[j][v]])
            for (Y, Z) in ((PB, p), (NB, n)):
                add([-b[j], -Y[v], Z[j][v]]); add([-b[j], Y[v], -Z[j][v]])
    for v in range(nv):
        add([-x[v], PA[v]]); add([-x[v], NB[v]])
        # p[i][v] <-> (PA & !x) | PB
        add([-p[i][v], PA[v], PB[v]]); add([-p[i][v], -x[v], PB[v]])
        add([p[i][v], -PB[v]]); add([p[i][v], -PA[v], x[v]])
        add([-n[i][v], NB[v], NA[v]]); add([-n[i][v], -x[v], NA[v]])
        add([n[i][v], -NA[v]]); add([n[i][v], -NB[v], x[v]])
        add([-p[i][v], -n[i][v]])  # no tautologies
# targets
tg = []
for k in range(H):
    T = {var(i, k) for i in range(P)}
    t = [new() for i in range(NL)]
    add(t)
    for i in range(NL):
        for v in range(nv):
            add([-t[i], -n[i][v]])
            if v not in T: add([-t[i], -p[i][v]])
    tg.append(t)
# every derived line is used later or is a target
for i in range(A, NL):
    users = [sel[j][0][i] for j in range(i + 1, NL)] + [sel[j][1][i] for j in range(i + 1, NL)] + [t[i] for t in tg]
    add(users)
t0 = time.time()
ok = S.solve()
print('L', L, 'SAT' if ok else 'UNSAT', f'{time.time()-t0:.0f}s', flush=True)
if ok:
    M = set(z for z in S.get_model() if z > 0)
    nm = lambda v: 'bcd'[v // H] + str(v % H + 1)
    def show(i): return ' ∨ '.join([nm(v) for v in range(nv) if p[i][v] in M] + ['¬' + nm(v) for v in range(nv) if n[i][v] in M]) or '⊥'
    for i in range(NL):
        if i < A: print(i, 'ax', show(i))
        else:
            a, b, x = sel[i]
            print(i, 'res', [j for j in range(i) if a[j] in M][0], [j for j in range(i) if b[j] in M][0], nm([v for v in range(nv) if x[v] in M][0]), show(i))
