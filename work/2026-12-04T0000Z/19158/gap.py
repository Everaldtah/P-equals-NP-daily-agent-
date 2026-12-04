# gap.py n : for every n x n one-a-side table up to row/col permutation and transpose, exact least size with
# AND/OR/NOT (fan-in 2) and with AND/OR only (constants allowed via a gate reading nothing: handled for all-1 tables).
# Prints tables whose monotone - general >= GAP (env, default 2n-4).
import sys, itertools, os
from pysat.solvers import Solver
n = int(sys.argv[1]); N = 2 * n
pts = [(i, j) for i in range(n) for j in range(n)]
def inp(p): return [1 if k == p[0] else 0 for k in range(n)] + [1 if k == p[1] else 0 for k in range(n)]
def canon(t):
    best = None
    rows = [[(t >> (n * i + j)) & 1 for j in range(n)] for i in range(n)]
    for M in (rows, [list(r) for r in zip(*rows)]):
        for rp in itertools.permutations(range(n)):
            for cp in itertools.permutations(range(n)):
                v = sum(M[rp[i]][cp[j]] << (n * i + j) for i in range(n) for j in range(n))
                if best is None or v < best: best = v
    return best
def size_ok(T, S, mono):
    tv = [(T >> (n * i + j)) & 1 for i, j in pts]
    if S == 0:
        return any(all(inp(p)[w] == tv[k] for k, p in enumerate(pts)) for w in range(N)) or not any(tv)
    cnt = [0]
    def nv(): cnt[0] += 1; return cnt[0]
    cl = []; val = {}
    for k, p in enumerate(pts):
        for w, b in enumerate(inp(p)): val[w, k] = b
    for g in range(S):
        w = N + g
        for k in range(len(pts)): val[w, k] = nv()
        ops = [nv() for _ in range(2 if mono else 3)]
        cl.append(ops)
        for a in range(len(ops)):
            for b in range(a): cl.append([-ops[a], -ops[b]])
        A = [nv() for _ in range(w)]; B = [nv() for _ in range(w)]
        cl.append(A); cl.append(B)
        for a in range(w):
            for b in range(a): cl.append([-A[a], -A[b]]); cl.append([-B[a], -B[b]])
        for a in range(w):
            for b in range(w):
                for k in range(len(pts)):
                    x = val[a, k]; y = val[b, k]; v = val[w, k]
                    def L(z, pos):
                        if isinstance(z, int) and z in (0, 1) and (a < N or b < N) and False: pass
                        return z
                    # build clauses with constants folded
                    for o, fn in enumerate(['and', 'or', 'not'][:len(ops)]):
                        for xv in (0, 1):
                            for yv in (0, 1):
                                r = (xv & yv) if fn == 'and' else (xv | yv) if fn == 'or' else 1 - xv
                                c = [-ops[o], -A[a], -B[b]]
                                ok = True
                                for z, zv in ((x, xv), (y, yv)):
                                    if (a < N and z is x) or (b < N and z is y):
                                        pass
                                for z, zv, isinp in ((x, xv, a < N), (y, yv, b < N)):
                                    if isinp:
                                        if z != zv: ok = False
                                    else:
                                        c.append(-z if zv else z)
                                if not ok: continue
                                c.append(v if r else -v)
                                cl.append(c)
    for k in range(len(pts)):
        v = val[N + S - 1, k]; cl.append([v] if tv[k] else [-v])
    s = Solver(name='cadical153', bootstrap_with=cl)
    return s.solve()
def least(T, mono, lim=12):
    for S in range(0, lim + 1):
        if size_ok(T, S, mono): return S
    return None
seen = {}
GAP = int(os.environ.get('GAP', str(2 * n - 4)))
W, NW = int(os.environ.get('W', '0')), int(os.environ.get('NW', '1'))
cls = sorted(set(canon(T) for T in range(1 << (n * n)))) if n <= 3 else None
if cls is None:
    import pickle
    cls = pickle.load(open('cls%d.pkl' % n, 'rb'))
for idx, T in enumerate(cls):
    if idx % NW != W: continue
    if T == 0 or T == (1 << (n * n)) - 1: continue
    g = least(T, False)
    ok = size_ok(T, g + GAP - 1, True)
    print('T', T, 'general', g, 'mono<=%d' % (g + GAP - 1), ok, flush=True)
    if not ok: print('CANDIDATE', T, g, flush=True)
