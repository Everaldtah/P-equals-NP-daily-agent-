# rep_sat2.py = rep_sat.py + DISTINCT=1 (default): all gate functions distinct, non-constant, not equal to an input;
#   no NOT of a NOT; env COUNTS=a,o,n exact AND/OR/NOT counts, NOTINP=0 no NOT of an input; NOTOUT=1 forbids a NOT output (use complement table + S-1 instead).
# rep_sat.py T S : compact exact-synthesis CNF for a 6x6 one-a-side table T (bit 6i+j; inputs r0..r5 = wires 0..5,
# c0..c5 = wires 6..11), S gates AND/OR/NOT fan-in 2, output = last gate. Per gate: one-hot selectors A,B,OP and
# per-point operand values a_p, b_p (O(wires*points) clauses instead of the pair encoding of promise_sat.py).
# env: MAXNOT=k, KISSAT=path (else pysat cadical153), CNF=path, USEALL=1 (every non-output gate is read later),
#      SEED=n (kissat --seed), OUTOP=0/1 (and/or output).
# Prints "SAT and a b;..;not a" (gate list, wires 12+) verified on the 36 points, or UNSAT.
import sys, os, itertools, subprocess
T, S = int(sys.argv[1]), int(sys.argv[2])
N = 12
pts = []; tv = []
for i in range(6):
    for j in range(6):
        pts.append([1 if k == i else 0 for k in range(6)] + [1 if k == j else 0 for k in range(6)])
        tv.append((T >> (6 * i + j)) & 1)
P = len(pts)
cnt = [0]
def nv(): cnt[0] += 1; return cnt[0]
cl = []
val = {}
for g in range(S):
    for p in range(P): val[N + g, p] = nv()
A = {}; B = {}; OP = {}; a = {}; b = {}
def exactly_one(xs):
    cl.append(list(xs))
    # sequential / pairwise AMO (small)
    for i in range(len(xs)):
        for j in range(i):
            cl.append([-xs[i], -xs[j]])
for g in range(S):
    w = N + g
    A[g] = [nv() for _ in range(w)]; B[g] = [nv() for _ in range(w)]; OP[g] = [nv(), nv(), nv()]
    exactly_one(A[g]); exactly_one(B[g]); exactly_one(OP[g])
    for p in range(P):
        a[g, p] = nv(); b[g, p] = nv()
    for i in range(w):
        for sel, aux in ((A[g], a), (B[g], b)):
            for p in range(P):
                if i < N:
                    cl.append([-sel[i], aux[g, p] if pts[p][i] else -aux[g, p]])
                else:
                    cl.append([-sel[i], -val[i, p], aux[g, p]]); cl.append([-sel[i], val[i, p], -aux[g, p]])
    an, orr, nt = OP[g]
    for p in range(P):
        x, y, v = a[g, p], b[g, p], val[w, p]
        cl += [[-an, -x, -y, v], [-an, x, -v], [-an, y, -v],
               [-orr, x, y, -v], [-orr, -x, v], [-orr, -y, v],
               [-nt, x, v], [-nt, -x, -v]]
    # operand order: B index > A index for and/or; for not, B = A
    for i in range(w):
        for j in range(i): cl.append([-A[g][i], -B[g][j]])
        cl.append([nt, -A[g][i], -B[g][i]])
        cl.append([-nt, -A[g][i], B[g][i]])
out = N + S - 1
for p in range(P): cl.append([val[out, p] if tv[p] else -val[out, p]])
if os.environ.get('MAXNOT', '') != '':
    from pysat.card import CardEnc
    enc = CardEnc.atmost(lits=[OP[g][2] for g in range(S)], bound=int(os.environ['MAXNOT']), top_id=cnt[0])
    cnt[0] = max(cnt[0], enc.nv); cl += enc.clauses
if os.environ.get('OUTOP', '') != '': cl.append([OP[S - 1][int(os.environ['OUTOP'])]])
if os.environ.get('USEALL', '1') == '1':
    for g in range(S - 1):
        w = N + g
        cl.append([A[h][w] for h in range(g + 1, S)] + [B[h][w] for h in range(g + 1, S)])
# gate-order symmetry (as promise_sat SYM): if gate g+1 does not read gate g, A(g+1) >= A(g)
for g in range(S - 1):
    w = N + g
    for i in range(w):
        for j in range(i):
            cl.append([-A[g][i], -A[g + 1][j], A[g + 1][w], B[g + 1][w]])
# no two gates compute the same function on the 36 points, and no constant gates

if os.environ.get('DISTINCT', '1') == '1':
    inpf = [tuple(pts[p][i] for p in range(P)) for i in range(N)]
    for g in range(S):
        w = N + g
        # non-constant
        cl.append([val[w, p] for p in range(P)]); cl.append([-val[w, p] for p in range(P)])
        # not equal to an input
        for f in inpf:
            cl.append([(-val[w, p] if f[p] else val[w, p]) for p in range(P)])
        for h in range(g):
            v = N + h
            d = [nv() for p in range(P)]
            for p in range(P):
                cl.append([-d[p], val[w, p], val[v, p]]); cl.append([-d[p], -val[w, p], -val[v, p]])
            cl.append(d)
        # no NOT of a NOT
        for h in range(g):
            cl.append([-OP[g][2], -A[g][N + h], -OP[h][2]])
if os.environ.get('NOTOUT', '') == '1': cl.append([-OP[S - 1][2]])
# exact op counts: COUNTS=a,o,n (ANDs, ORs, NOTs); NOTINP=0 forbids a NOT reading an input
if os.environ.get('COUNTS', ''):
    from pysat.card import CardEnc, EncType
    for k, c in enumerate(map(int, os.environ['COUNTS'].split(','))):
        enc = CardEnc.equals(lits=[OP[g][k] for g in range(S)], bound=c, top_id=cnt[0], encoding=EncType.seqcounter)
        cnt[0] = max(cnt[0], enc.nv); cl += enc.clauses
if os.environ.get('NOTINP', '') == '0':
    for g in range(S):
        for i in range(N): cl.append([-OP[g][2], -A[g][i]])
print('vars', cnt[0], 'clauses', len(cl), flush=True)
ks = os.environ.get('KISSAT', '')
if ks:
    fn = os.environ.get('CNF', '/tmp/rs_%d.cnf' % os.getpid())
    with open(fn, 'w') as f:
        f.write('p cnf %d %d\n' % (cnt[0], len(cl)))
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    cmd = [ks, '-q'] + (['--seed=%s' % os.environ['SEED']] if os.environ.get('SEED') else []) + [fn]
    o = subprocess.run(cmd, capture_output=True, text=True).stdout
    os.remove(fn)
    sat = any(l.startswith('s SATISFIABLE') for l in o.splitlines())
    M = set(int(t) for l in o.splitlines() if l.startswith('v') for t in l.split()[1:] if int(t) > 0)
else:
    from pysat.solvers import Solver
    s = Solver(name='cadical153', bootstrap_with=cl)
    sat = s.solve(); M = set(x for x in (s.get_model() or []) if x > 0)
if not sat: print('UNSAT'); sys.exit(0)
res = []
for g in range(S):
    i = [k for k, x in enumerate(A[g]) if x in M][0]; j = [k for k, x in enumerate(B[g]) if x in M][0]
    o = ['and', 'or', 'not'][[k for k, x in enumerate(OP[g]) if x in M][0]]
    res.append((o, i, j))
ok = True
for p in range(P):
    wv = list(pts[p])
    for o, i, j in res: wv.append(wv[i] & wv[j] if o == 'and' else wv[i] | wv[j] if o == 'or' else 1 - wv[i])
    ok &= wv[-1] == tv[p]
print('verified', ok)
print('SAT ' + ';'.join('not %d' % i if o == 'not' else '%s %d %d' % (o, i, j) for o, i, j in res), flush=True)
