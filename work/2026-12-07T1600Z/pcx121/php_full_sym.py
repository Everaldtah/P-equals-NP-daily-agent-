# Exact SAT: plain resolution refutation of PHP n->3 whose body is invariant under the hole rotation k -> k+1:
# after the axioms come K slots, each an orbit of 3 lines (rep, sigma rep, sigma^2 rep) or one rotation-invariant
# line, then a free tail of T lines (no symmetry), the last line empty.  Total derived lines <= B.
# usage: python3 php_full_sym.py n K T B [solver]
import sys, itertools
from pysat.formula import IDPool
from pysat.solvers import Solver
from pysat.card import CardEnc
n, K, T, B = map(int, sys.argv[1:5]); SOLV = sys.argv[5] if len(sys.argv) > 5 else 'cadical153'
H = 3; NV = n * H
var = lambda p, k: 3 * p + k
sig = lambda v: 3 * (v // 3) + (v % 3 + 1) % 3
LITS = [(v, s) for v in range(NV) for s in (0, 1)]
sigl = lambda l: (sig(l[0]), l[1])
def sigr(l, r):
    for _ in range(r % 3): l = sigl(l)
    return l
AX = [frozenset((var(p, k), 1) for k in range(H)) for p in range(n)]
for k in range(H):
    for p, q in itertools.combinations(range(n), 2): AX.append(frozenset({(var(p, k), 0), (var(q, k), 0)}))
A = len(AX); L = A + 3 * K + T
pool = IDPool(); cl = []
def X(i, l):
    if i < A: return l in AX[i]
    if i < A + 3 * K:
        o, r = divmod(i - A, 3)
        return pool.id(('x', o, sigr(l, 3 - r)))
    return pool.id(('t', i, l))
def derive(i, key, R):  # line i (with literal vars R(l)) is a resolvent of two earlier lines
    par = list(range(i))
    p1 = [pool.id(('p1', key, j)) for j in par]; p2 = [pool.id(('p2', key, j)) for j in par]
    pv = [pool.id(('pv', key, v)) for v in range(NV)]
    for g in (p1, p2, pv):
        cl.append(g)
        for a, b in itertools.combinations(g, 2): cl.append([-a, -b])
    for l in LITS:
        Cl = pool.id(('C', key, l)); Dl = pool.id(('D', key, l))
        for t, j in enumerate(par):
            x = X(j, l)
            for sel, Y in ((p1[t], Cl), (p2[t], Dl)):
                if x is True: cl.append([-sel, Y])
                elif x is False: cl.append([-sel, -Y])
                else: cl.append([-sel, -Y, x]); cl.append([-sel, Y, -x])
        v, s = l; Rl = R(l)
        if s == 1:
            cl.append([-Cl, pv[v], Rl]); cl.append([-Dl, Rl]); cl.append([-Rl, Dl, Cl]); cl.append([-Rl, Dl, -pv[v]])
        else:
            cl.append([-Dl, pv[v], Rl]); cl.append([-Cl, Rl]); cl.append([-Rl, Cl, Dl]); cl.append([-Rl, Cl, -pv[v]])
    for v in range(NV):
        cl.append([-pv[v], pool.id(('C', key, (v, 1)))]); cl.append([-pv[v], pool.id(('D', key, (v, 0)))])
        cl.append([-R((v, 0)), -R((v, 1))])
for o in range(K): derive(A + 3 * o, ('o', o), lambda l, o=o: pool.id(('x', o, l)))
for i in range(A + 3 * K, L): derive(i, ('t', i), lambda l, i=i: pool.id(('t', i, l)))
for l in LITS: cl.append([-X(L - 1, l)])
fx = [pool.id(('fx', o)) for o in range(K)]
for o in range(K):
    for l in LITS: cl.append([-fx[o], -pool.id(('x', o, l)), pool.id(('x', o, sigl(l)))])
need = max(0, -(-(3 * K + T - B) // 2))
top = pool.top
if need > 0:
    enc = CardEnc.atleast(lits=fx, bound=need, top_id=top); cl.extend(enc.clauses)
print('n', n, 'K', K, 'T', T, 'B', B, 'fixed slots needed', need, 'vars', pool.top, 'clauses', len(cl), flush=True)
S = Solver(name=SOLV, bootstrap_with=cl)
r = S.solve(); print('SAT' if r else 'UNSAT', flush=True)
if r:
    m = set(x for x in S.get_model() if x > 0)
    name = lambda l: ('' if l[1] else '~') + 'abcdefg'[l[0] // 3] + str(l[0] % 3 + 1)
    val = lambda x: x is True or (x is not False and x in m)
    for i in range(L):
        if i < A: how = 'ax'
        elif i < A + 3 * K and (i - A) % 3:
            how = 'rot of %d' % (i - 1)
            if pool.id(('fx', (i - A) // 3)) in m: how = 'copy (fixed slot)'
        else:
            key = ('o', (i - A) // 3) if i < A + 3 * K else ('t', i)
            a = [j for j in range(i) if pool.id(('p1', key, j)) in m][0]; b = [j for j in range(i) if pool.id(('p2', key, j)) in m][0]
            v = [v for v in range(NV) if pool.id(('pv', key, v)) in m][0]
            how = 'res %d %d on %s' % (a, b, name((v, 1)))
        print(i, how, ':', ' v '.join(name(l) for l in LITS if val(X(i, l))))
