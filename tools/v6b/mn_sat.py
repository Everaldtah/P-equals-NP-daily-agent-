# mn_sat.py T S K : 6x6 one-a-side synthesis with MULTI-INPUT nodes (removes OR/AND-chain ordering symmetry).
# K nodes, each AND or OR over a subset (>= 2) of items (12 inputs r0..r5,c0..c5 and earlier nodes), or NOT of one item.
# Gate cost = sum over AND/OR nodes of (items - 1) + number of NOT nodes <= S. Output = last node. Every node except the
# last is read by a later node. Expands the answer to fan-in-2 gates (wires 12+), verifies on the 36 points, prints
# "SAT gates" or UNSAT. env: KISSAT=path (else pysat cadical153), CNF=path, SEED, MAXNOT=k, OUTOP=0/1/2 (and/or/not),
# NOTINP=0 (no NOT of an input).
import sys, os, subprocess
from pysat.card import CardEnc, EncType
T, S, K = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
N = 12; P = 36
pts = []; tv = []
for i in range(6):
    for j in range(6):
        pts.append([1 if k == i else 0 for k in range(6)] + [1 if k == j else 0 for k in range(6)])
        tv.append((T >> (6 * i + j)) & 1)
cnt = [0]
def nv(): cnt[0] += 1; return cnt[0]
cl = []
val = {}
for k in range(K):
    for p in range(P): val[N + k, p] = nv()
def lit_item(x, p):  # returns (const or var)
    if x < N: return ('c', pts[p][x])
    return ('v', val[x, p])
sel = {}; isand = {}; isor = {}; isnot = {}
for k in range(K):
    w = N + k
    sel[k] = [nv() for _ in range(w)]
    isand[k], isor[k], isnot[k] = nv(), nv(), nv()
    cl.append([isand[k], isor[k], isnot[k]])
    cl += [[-isand[k], -isor[k]], [-isand[k], -isnot[k]], [-isor[k], -isnot[k]]]
    # not: exactly one item; and/or: at least two items
    enc = CardEnc.atmost(lits=sel[k], bound=1, top_id=cnt[0], encoding=EncType.seqcounter)
    cnt[0] = max(cnt[0], enc.nv)
    for c in enc.clauses: cl.append([-isnot[k]] + c)
    cl.append(sel[k][:])  # at least one item
    # at least two for and/or: for each item x, (isand|isor) & sel_x -> some other sel
    for x in range(w):
        cl.append([isnot[k], -sel[k][x]] + [sel[k][y] for y in range(w) if y != x])
    for p in range(P):
        v = val[w, p]
        anyfalse = []  # for AND: v <-> all selected items true
        anytrue = []
        for x in range(w):
            t, l = lit_item(x, p)
            s = sel[k][x]
            if t == 'c':
                if l == 0:
                    cl.append([-isand[k], -s, -v])      # and: selected false item -> v false
                    anyfalse.append(s)
                    cl.append([-isnot[k], -s, v])       # not of 0 -> 1
                else:
                    cl.append([-isor[k], -s, v])
                    anytrue.append(s)
                    cl.append([-isnot[k], -s, -v])
            else:
                cl.append([-isand[k], -s, l, -v])
                cl.append([-isor[k], -s, -l, v])
                cl.append([-isnot[k], -s, l, v]); cl.append([-isnot[k], -s, -l, -v])
                d1 = nv(); cl += [[-d1, s], [-d1, -l]]; anyfalse.append(d1)   # d1 -> s & ~l
                d2 = nv(); cl += [[-d2, s], [-d2, l]]; anytrue.append(d2)
        cl.append([-isand[k], v] + anyfalse)   # and: no selected false item -> v
        cl.append([-isor[k], -v] + anytrue)    # or: v -> some selected true item
    # non-constant node
    cl.append([val[w, p] for p in range(P)]); cl.append([-val[w, p] for p in range(P)])
# distinct node functions, not equal to an input
inpf = [tuple(pts[p][i] for p in range(P)) for i in range(N)]
for k in range(K):
    w = N + k
    for f in inpf: cl.append([(-val[w, p] if f[p] else val[w, p]) for p in range(P)])
    for h in range(k):
        v = N + h
        d = [nv() for p in range(P)]
        for p in range(P): cl.append([-d[p], val[w, p], val[v, p]]); cl.append([-d[p], -val[w, p], -val[v, p]])
        cl.append(d)
        # an AND node does not read an AND node (it could be merged) unless that node is read twice: skipped (sound only
        # with fanout info). NOT does not read NOT:
        cl.append([-isnot[k], -sel[k][v], -isnot[h]])
out = N + K - 1
for p in range(P): cl.append([val[out, p] if tv[p] else -val[out, p]])
for k in range(K - 1):
    cl.append([sel[h][N + k] for h in range(k + 1, K)])
# cost: sum_all |sel| + #not - K <= S
lits = [s for k in range(K) for s in sel[k]] + [isnot[k] for k in range(K)]
enc = CardEnc.atmost(lits=lits, bound=S + K, top_id=cnt[0], encoding=EncType.totalizer)
cnt[0] = max(cnt[0], enc.nv); cl += enc.clauses
if os.environ.get('MAXNOT', '') != '':
    enc = CardEnc.atmost(lits=[isnot[k] for k in range(K)], bound=int(os.environ['MAXNOT']), top_id=cnt[0], encoding=EncType.seqcounter)
    cnt[0] = max(cnt[0], enc.nv); cl += enc.clauses
if os.environ.get('OUTOP', '') != '':
    cl.append([[isand, isor, isnot][int(os.environ['OUTOP'])][K - 1]])
if os.environ.get('NOTINP', '') == '0':
    for k in range(K):
        for x in range(N): cl.append([-isnot[k], -sel[k][x]])
print('vars', cnt[0], 'clauses', len(cl), flush=True)
ks = os.environ.get('KISSAT', '')
if ks:
    fn = os.environ.get('CNF', 'mn_%d.cnf' % os.getpid())
    with open(fn, 'w') as f:
        f.write('p cnf %d %d\n' % (cnt[0], len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    cmd = [ks, '-q'] + (['--seed=%s' % os.environ['SEED']] if os.environ.get('SEED') else []) + [fn]
    r = subprocess.run(cmd, capture_output=True, text=True)
    o = r.stdout
    os.remove(fn)
    if r.returncode not in (10, 20): print('SOLVER ENDED rc', r.returncode); sys.exit(1)
    sat = r.returncode == 10
    M = set(int(t) for l in o.splitlines() if l.startswith('v') for t in l.split()[1:] if int(t) > 0)
else:
    from pysat.solvers import Solver
    s = Solver(name='cadical153', bootstrap_with=cl)
    sat = s.solve(); M = set(x for x in (s.get_model() or []) if x > 0)
if not sat: print('UNSAT'); sys.exit(0)
# expand nodes into fan-in-2 gates
gates = []; wire = {}
for i in range(N): wire[i] = i
for k in range(K):
    items = [wire[x] for x in range(N + k) if sel[k][x] in M]
    if isnot[k] in M:
        gates.append(('not', items[0], items[0]))
    else:
        op = 'and' if isand[k] in M else 'or'
        cur = items[0]
        for y in items[1:]:
            gates.append((op, cur, y)); cur = N + len(gates) - 1
    wire[N + k] = N + len(gates) - 1
ok = True
for p in range(P):
    wv = list(pts[p])
    for o, i, j in gates: wv.append(wv[i] & wv[j] if o == 'and' else wv[i] | wv[j] if o == 'or' else 1 - wv[i])
    ok &= wv[-1] == tv[p]
print('verified', ok, 'gates', len(gates))
print('SAT ' + ';'.join('not %d' % i if o == 'not' else '%s %d %d' % (o, i, j) for o, i, j in gates), flush=True)
