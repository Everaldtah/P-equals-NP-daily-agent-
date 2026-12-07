# Exact SAT: rotation-symmetric general-DAG resolution T-part for PHP 4->3.
# env UNIT=1: instead use all 22 axioms of PHP 4->3 (pigeons a,b,c,d) and require a line within {~a1}
# (then P_a with ~a1, ~a2, ~a3 ends the refutation in 3 more lines).
# From the 12 axioms over pigeons b,c,d (P_b, P_c, P_d, 9 hole clauses), derive with N = 3*K resolution lines
# (K orbits under the hole rotation k -> k+1) a line whose literals lie within T_1 = b1 v c1 v d1 (then its
# rotations give T_2, T_3).  Lines need not be regular; weakening is not used (a subclause is allowed as output).
# usage: python3 php_tpart_dag.py K [solver] [nosym | fixed:B]  (fixed:B: K slots, each an orbit (3 lines) or a
# rotation-invariant line (1 line), total lines <= B)
# python3 php_tpart_dag.py K [solver] [nosym]   (nosym: K = number of lines, no rotation symmetry; needs
# lines within T_1, T_2 and T_3)
import sys, itertools, os
UNIT = os.environ.get('UNIT') == '1'
from pysat.formula import IDPool
from pysat.solvers import Solver
from pysat.card import CardEnc
K = int(sys.argv[1]); SOLV = sys.argv[2] if len(sys.argv) > 2 else 'cadical153'
NOSYM = len(sys.argv) > 3 and sys.argv[3] == 'nosym'
G = 1 if NOSYM else 3  # lines per orbit
FIXB = int(sys.argv[3].split(':')[1]) if len(sys.argv) > 3 and sys.argv[3].startswith('fixed') else None
P, H = (4, 3) if UNIT else (3, 3); NV = 3 * P
var = lambda p, k: 3 * p + k
sig = lambda v: 3 * (v // 3) + (v % 3 + 1) % 3
LITS = [(v, s) for v in range(NV) for s in (0, 1)]  # s=1 positive
sigl = lambda l: (sig(l[0]), l[1])
AX = [frozenset((var(p, k), 1) for k in range(H)) for p in range(P)]
for k in range(H):
    for p, q in itertools.combinations(range(P), 2): AX.append(frozenset({(var(p, k), 0), (var(q, k), 0)}))
A = len(AX); N = G * K; L = A + N
pool = IDPool(); cl = []
def X(i, l):  # literal l in line i (returns a SAT literal or True/False constant)
    if i < A: return l in AX[i]
    o, r = divmod(i - A, G)
    # line A+3o+r = sigma^r(rep o): l in it iff sigma^{-r}(l) in rep
    ll = l
    for _ in range((3 - r) % 3): ll = sigl(ll)
    return pool.id(('x', o, ll))
for o in range(K):
    i0 = A + G * o
    par = list(range(i0))
    p1 = [pool.id(('p1', o, i)) for i in par]; p2 = [pool.id(('p2', o, i)) for i in par]
    pv = [pool.id(('pv', o, v)) for v in range(NV)]
    for g in (p1, p2, pv):
        cl.append(g)
        for a, b in itertools.combinations(g, 2): cl.append([-a, -b])
    for l in LITS:
        Cl = pool.id(('C', o, l)); Dl = pool.id(('D', o, l))
        for t, i in enumerate(par):
            x = X(i, l)
            for sel, Y in ((p1[t], Cl), (p2[t], Dl)):
                if x is True: cl.append([-sel, Y])
                elif x is False: cl.append([-sel, -Y])
                else: cl.append([-sel, -Y, x]); cl.append([-sel, Y, -x])
        v, s = l
        R = pool.id(('x', o, l))
        # R <-> (C and not(pivot v and s==1)) or (D and not(pivot v and s==0))
        if s == 1:
            cl.append([-Cl, pv[v], R]); cl.append([-Dl, R])
            cl.append([-R, Dl, Cl]); cl.append([-R, Dl, -pv[v]])
        else:
            cl.append([-Dl, pv[v], R]); cl.append([-Cl, R])
            cl.append([-R, Cl, Dl]); cl.append([-R, Cl, -pv[v]])
    for v in range(NV):  # pivot: (v,1) in C, (v,0) in D
        cl.append([-pv[v], pool.id(('C', o, (v, 1)))]); cl.append([-pv[v], pool.id(('D', o, (v, 0)))])
    # no tautologies (never useful)
    for v in range(NV): cl.append([-pool.id(('x', o, (v, 0))), -pool.id(('x', o, (v, 1)))])
for k in (range(3) if NOSYM else range(1)):
    T1 = {(var(0, 0), 0)} if UNIT else {(var(p, k), 1) for p in range(P)}
    outs = []
    for o in range(K):
        u = pool.id(('out', o, k)); outs.append(u)
        for l in LITS:
            if l not in T1: cl.append([-u, -pool.id(('x', o, l))])
    cl.append(outs)
if FIXB is not None:
    fx = [pool.id(('fx', o)) for o in range(K)]
    for o in range(K):
        for l in LITS: cl.append([-fx[o], -pool.id(('x', o, l)), pool.id(('x', o, sigl(l)))])
    need = max(0, -(-(3 * K - FIXB) // 2))
    if need > 0:
        enc = CardEnc.atleast(lits=fx, bound=need, top_id=pool.top); cl.extend(enc.clauses)
        pool.occupy(pool.top + 1, enc.nv)
    print('fixed slots needed', need, flush=True)
if os.environ.get('USEFUL') == '1' and not NOSYM and FIXB is None:
    # every orbit except the last is a parent of a later orbit rep; every axiom orbit is used
    def orb_members(i):
        if i < A: return [j for j in range(A) if AX[j] in (AX[i], frozenset(map(sigl, AX[i])), frozenset(map(lambda l: sigl(sigl(l)), AX[i])))]
        o = (i - A) // 3; return [A + 3 * o + r for r in range(3)]
    groups = [orb_members(i) for i in range(A)] + [orb_members(A + 3 * o) for o in range(K - 1)]
    seen = set()
    for g in groups:
        if tuple(g) in seen: continue
        seen.add(tuple(g))
        uses = [pool.id((p, o2, j)) for o2 in range(K) for j in g if j < A + 3 * o2 for p in ('p1', 'p2')]
        cl.append(uses)
if not NOSYM: cl.append([pool.id(('out', K - 1, 0))])  # symmetry breaking: the output is the last orbit
print('K', K, 'lines', N, 'vars', pool.top, 'clauses', len(cl), flush=True)
S = Solver(name=SOLV, bootstrap_with=cl)
r = S.solve(); print('SAT' if r else 'UNSAT', flush=True)
if r:
    m = set(x for x in S.get_model() if x > 0)
    name = lambda l: ('' if l[1] else '~') + ('abcd' if UNIT else 'bcd')[l[0] // 3] + str(l[0] % 3 + 1)
    def line(i):
        if i < A: return sorted(AX[i])
        return sorted(l for l in LITS if (lambda x: x is True or (x is not False and x in m))(X(i, l)))
    for i in range(L):
        how = 'ax'
        if i >= A and (i - A) % G == 0:
            o = (i - A) // G
            a = [j for j in range(i) if pool.id(('p1', o, j)) in m][0]; b = [j for j in range(i) if pool.id(('p2', o, j)) in m][0]
            v = [v for v in range(NV) if pool.id(('pv', o, v)) in m][0]
            how = 'res %d %d on %s' % (a, b, name((v, 1)))
        elif i >= A: how = 'rot of %d' % (i - 1)
        print(i, how, ' v '.join(name(l) for l in line(i)))
