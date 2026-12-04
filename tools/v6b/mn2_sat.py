# mn2_sat.py T S K : 6x6 one-a-side synthesis over "OR-term" nodes (removes OR-chain symmetry; K is small, ~4-7).
# Items: 12 inputs r0..r5,c0..c5 (wires 0..11) and earlier nodes. An OR-term is a nonempty subset of items (value =
# OR of them, cost |term|-1). Node kinds: AND(term1, term2) cost |t1|+|t2|-1; NOT(term1) cost |t1|; OR(term1) with
# |t1| >= 2, cost |t1|-1 (a shared OR, read >= 2 times unless it is the output). Output = last node. Every node except
# the last is read. Total cost <= S. Expands to fan-in-2 gates, verifies, prints "SAT gates" or UNSAT.
# env: ANDSYM=1 (default; AND terms disjoint, ordered by min item), KISSAT=path (else pysat cadical153), CNF=path, SEED, MAXNOT=k, NAND=k (exact AND nodes), OUTOP=0/1/2 (and/or/not).
import sys, os, subprocess
from pysat.card import CardEnc, EncType
T, S, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
N = 12; P = 36
pts = []; tv = []
for i in range(6):
    for j in range(6):
        pts.append([1 if k == i else 0 for k in range(6)] + [1 if k == j else 0 for k in range(6)])
        tv.append((T >> (6 * i + j)) & 1)
# env FIXED="op a b;..." (fan-in-2 gates, wires 12+): kept gates; their wires become free items; S counts new gates only
FIXED = [g.split() for g in os.environ.get('FIXED', '').split(';') if g.strip()]
for p in range(P):
    wv = pts[p]
    for g in FIXED:
        a = wv[int(g[1])]
        wv.append(1 - a if g[0] == 'not' else (a & wv[int(g[2])] if g[0] == 'and' else a | wv[int(g[2])]))
N = 12 + len(FIXED)
cnt = [0]
def nv(): cnt[0] += 1; return cnt[0]
cl = []
def card(lits, bound, kind='atmost'):
    f = CardEnc.atmost if kind == 'atmost' else (CardEnc.equals if kind == 'equals' else CardEnc.atleast)
    enc = f(lits=lits, bound=bound, top_id=cnt[0], encoding=EncType.seqcounter if len(lits) < 30 else EncType.totalizer)
    cnt[0] = max(cnt[0], enc.nv); return enc.clauses
val = {}
for k in range(K):
    for p in range(P): val[N + k, p] = nv()
sel = {}; tval = {}; kind = {}
for k in range(K):
    w = N + k
    ka, ko, kn = nv(), nv(), nv(); kind[k] = (ka, ko, kn)
    cl += [[ka, ko, kn], [-ka, -ko], [-ka, -kn], [-ko, -kn]]
    for s in range(2):
        sel[k, s] = [nv() for _ in range(w)]
        for p in range(P):
            t = nv(); tval[k, s, p] = t
            ds = []
            for x in range(w):
                sx = sel[k, s][x]
                if x < N:
                    if pts[p][x]: cl.append([-sx, t]); ds.append(sx)
                else:
                    l = val[x, p]
                    cl.append([-sx, -l, t])
                    d = nv(); cl += [[-d, sx], [-d, l]]; ds.append(d)
            cl.append([-t] + ds)
    # term sizes: term1 nonempty; term2 nonempty iff AND
    cl.append(sel[k, 0][:])
    cl.append([-ka] + sel[k, 1])
    for x in range(w): cl.append([ka, -sel[k, 1][x]])
    # OR node: >= 2 items in term1
    for x in range(w):
        cl.append([-ko, -sel[k, 0][x]] + [sel[k, 0][y] for y in range(w) if y != x])
    # AND terms ordered: term1 has the smaller first item? (light symmetry: min item of t1 <= min item of t2)
    if os.environ.get('ANDSYM', '1') == '1':
        # AND terms share no item ((a|b)&(a|c) = a|(b&c) is cheaper) and min item of t1 < min item of t2
        for x in range(w):
            cl.append([-sel[k, 0][x], -sel[k, 1][x]])
            cl.append([-sel[k, 1][x]] + [sel[k, 0][y] for y in range(x)])
    for p in range(P):
        v = val[w, p]; t1 = tval[k, 0, p]; t2 = tval[k, 1, p]
        cl += [[-ka, -t1, -t2, v], [-ka, t1, -v], [-ka, t2, -v]]
        cl += [[-ko, -t1, v], [-ko, t1, -v]]
        cl += [[-kn, t1, v], [-kn, -t1, -v]]
    cl.append([val[w, p] for p in range(P)]); cl.append([-val[w, p] for p in range(P)])
# distinct node functions, not an input; a shared OR node is read at least twice unless it is the output
inpf = [tuple(pts[p][i] for p in range(P)) for i in range(N)]
for k in range(K):
    w = N + k
    for f in inpf: cl.append([(-val[w, p] if f[p] else val[w, p]) for p in range(P)])
    for h in range(k):
        v = N + h
        d = [nv() for p in range(P)]
        for p in range(P): cl.append([-d[p], val[w, p], val[v, p]]); cl.append([-d[p], -val[w, p], -val[v, p]])
        cl.append(d)
    if k < K - 1:
        readers = [sel[h, s][w] for h in range(k + 1, K) for s in range(2)]
        cl.append(readers)
        for c in card(readers, 2, 'atleast'): cl.append([-kind[k][1]] + c)
out = N + K - 1
for p in range(P): cl.append([val[out, p] if tv[p] else -val[out, p]])
lits = [s for k in range(K) for t in range(2) for s in sel[k, t]] + [kind[k][2] for k in range(K)]
cl += card(lits, S + K)
if os.environ.get('MAXNOT', '') != '': cl += card([kind[k][2] for k in range(K)], int(os.environ['MAXNOT']))
if os.environ.get('NAND', '') != '': cl += card([kind[k][0] for k in range(K)], int(os.environ['NAND']), 'equals')
if os.environ.get('OUTOP', '') != '': cl.append([kind[K - 1][int(os.environ['OUTOP'])]])
print('vars', cnt[0], 'clauses', len(cl), flush=True)
ks = os.environ.get('KISSAT', '')
if ks:
    fn = os.environ.get('CNF', 'mn2_%d.cnf' % os.getpid())
    with open(fn, 'w') as f:
        f.write('p cnf %d %d\n' % (cnt[0], len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    cmd = [ks, '-q'] + (['--seed=%s' % os.environ['SEED']] if os.environ.get('SEED') else []) + [fn]
    r = subprocess.run(cmd, capture_output=True, text=True)
    os.remove(fn)
    if r.returncode not in (10, 20): print('SOLVER ENDED rc', r.returncode); sys.exit(1)
    sat = r.returncode == 10
    M = set(int(t) for l in r.stdout.splitlines() if l.startswith('v') for t in l.split()[1:] if int(t) > 0)
else:
    from pysat.solvers import Solver
    s = Solver(name='cadical153', bootstrap_with=cl)
    sat = s.solve(); M = set(x for x in (s.get_model() or []) if x > 0)
if not sat: print('UNSAT'); sys.exit(0)
gates = [(g[0], int(g[1]), int(g[-1])) for g in FIXED]; wire = {i: i for i in range(N)}
def orchain(items):
    cur = items[0]
    for y in items[1:]:
        gates.append(('or', cur, y)); cur = 11 + len(gates)
    return cur
for k in range(K):
    t1 = [wire[x] for x in range(N + k) if sel[k, 0][x] in M]
    t2 = [wire[x] for x in range(N + k) if sel[k, 1][x] in M]
    if kind[k][0] in M:
        a = orchain(t1); b = orchain(t2); gates.append(('and', a, b))
    elif kind[k][2] in M:
        a = orchain(t1); gates.append(('not', a, a))
    else:
        orchain(t1)
    wire[N + k] = 11 + len(gates)
ok = True
for p in range(P):
    wv = list(pts[p][:12])
    for o, i, j in gates: wv.append(wv[i] & wv[j] if o == 'and' else wv[i] | wv[j] if o == 'or' else 1 - wv[i])
    ok &= wv[-1] == tv[p]
print('verified', ok, 'gates', len(gates))
print('SAT ' + ';'.join('not %d' % i if o == 'not' else '%s %d %d' % (o, i, j) for o, i, j in gates), flush=True)
