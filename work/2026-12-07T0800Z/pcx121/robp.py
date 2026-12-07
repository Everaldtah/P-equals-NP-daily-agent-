# CEGAR SAT search: read-once branching program (= regular resolution refutation) for PHP m->n
# with N internal nodes; lines = N + #axioms. usage: robp.py m n N [seed]
import sys, itertools, random, time
from pysat.solvers import Solver
m, n, N = map(int, sys.argv[1:4]); seed = int(sys.argv[4]) if len(sys.argv) > 4 else 0
SOLVER = sys.argv[5] if len(sys.argv) > 5 else 'cadical153'
V = [(i, k) for i in range(m) for k in range(n)]; nv = len(V); idx = {v: t for t, v in enumerate(V)}
AX = []  # list of literal lists (var index, sign) ; clause satisfied if some literal true
for i in range(m): AX.append([(idx[(i, k)], 1) for k in range(n)])
for k in range(n):
    for i in range(m):
        for j in range(i + 1, m): AX.append([(idx[(i, k)], 0), (idx[(j, k)], 0)])
A = len(AX)
def fals(p, a): return all(((p >> v) & 1) != s for v, s in AX[a])
cnt = [0]
def new():
    cnt[0] += 1; return cnt[0]
q = [[new() for j in range(nv)] for v in range(N)]
T = lambda v: list(range(v + 1, N)) + [N + a for a in range(A)]
c = [[{t: new() for t in T(v)} for b in range(2)] for v in range(N)]
anc = [[new() for j in range(nv)] for v in range(N)]
S = Solver(name=SOLVER)
def amo(xs):
    for a, b in itertools.combinations(xs, 2): S.add_clause([-a, -b])
for v in range(N):
    S.add_clause(q[v]); amo(q[v])
    for b in range(2): S.add_clause(list(c[v][b].values())); amo(list(c[v][b].values()))
    for j in range(nv): S.add_clause([-anc[v][j], -q[v][j]])
    # children differ
    for t in T(v): S.add_clause([-c[v][0][t], -c[v][1][t]])
for u in range(N):
    for t in range(u + 1, N):
        for b in range(2):
            for j in range(nv):
                S.add_clause([-c[u][b][t], -q[u][j], anc[t][j]])
                S.add_clause([-c[u][b][t], -anc[u][j], anc[t][j]])
# every non-root node has a parent (no waste)
for t in range(1, N):
    S.add_clause([c[u][b][t] for u in range(t) for b in range(2)])
# symmetry: root queries var 0
S.add_clause([q[0][0]])
pts = []
def addpt(p):
    r = [new() for v in range(N)]; val = [new() for v in range(N)]
    S.add_clause([r[0]])
    for v in range(N):
        ones = [q[v][j] for j in range(nv) if (p >> j) & 1]
        zeros = [q[v][j] for j in range(nv) if not (p >> j) & 1]
        S.add_clause([-val[v]] + ones)
        for z in zeros: S.add_clause([-val[v], -z])
        for o in ones: S.add_clause([val[v], -o])
        for t in T(v):
            for b in range(2):
                lit = val[v] if b == 0 else -val[v]
                if t < N: S.add_clause([-r[v], lit, -c[v][b][t], r[t]])
                elif not fals(p, t - N): S.add_clause([-r[v], lit, -c[v][b][t]])
    pts.append(p)
def decode(model):
    M = set(x for x in model if x > 0); prog = []
    for v in range(N):
        j = [j for j in range(nv) if q[v][j] in M][0]
        ch = [[t for t in T(v) if c[v][b][t] in M][0] for b in range(2)]
        prog.append((j, ch[0], ch[1]))
    return prog
def run(prog, p):
    v = 0
    while v < N:
        j, c0, c1 = prog[v]; v = c1 if (p >> j) & 1 else c0
    return v - N
# initial points: critical assignments
crit = [p for p in range(1 << nv) if sum(fals(p, a) for a in range(A)) == 1]
random.seed(seed)
for p in crit: addpt(p)
t0 = time.time(); it = 0
while True:
    it += 1
    ok = S.solve()
    print(f'iter {it} pts {len(pts)} sat {ok} t {time.time()-t0:.0f}', flush=True)
    if not ok: print('UNSAT'); break
    prog = decode(S.get_model())
    bad = [p for p in range(1 << nv) if not fals(p, run(prog, p))]
    if not bad:
        print('FOUND', prog); break
    random.shuffle(bad)
    for p in bad[:20]: addpt(p)
