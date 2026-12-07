# Exact SAT search: is there a Res(+) refutation (Lean IsLinRefutation semantics: axiom / syntactic resolvent on a
# linear form / semantic weakening) of PHP n->m with at most N lines?  Forms restricted to FORMS env (default: all).
# All axioms are used (each has a point falsifying only it), so lines 0..A-1 are the axioms in order.
# usage: python3 resxor_sat.py n m N [maxsupport]
import sys, itertools
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Solver
n, m, N = map(int, sys.argv[1:4]); MAXS = int(sys.argv[4]) if len(sys.argv) > 4 else 99
V = [(i, j) for i in range(n) for j in range(m)]; nv = len(V); idx = {v: k for k, v in enumerate(V)}
forms = [1 << q for q in range(nv)] + [sum(1 << idx[(i, j)] for j in range(m)) for i in range(n)] + [sum(1 << idx[(i, j)] for i in range(n)) for j in range(m)]
pts = range(1 << nv)
par = lambda f, p: bin(f & p).count('1') & 1
axioms = []
for i in range(n): axioms.append(frozenset(((1 << idx[(i, j)]), 1) for j in range(m)))
for j in range(m):
    for a, b in itertools.combinations(range(n), 2):
        axioms.append(frozenset({((1 << idx[(a, j)]), 0), ((1 << idx[(b, j)]), 0)}))
eqs = [(f, b) for f in forms for b in (0, 1)]
pool = IDPool(); cl = []
E = lambda k, g: pool.id(('e', k, g)); Z = lambda k, p: pool.id(('z', k, p))
for k in range(N):
    for p in pts:  # z[k][p] <-> no equation of line k holds at p
        hold = [E(k, (f, b)) for (f, b) in eqs if par(f, p) == b]
        for h in hold: cl.append([-Z(k, p), -h])
        cl.append([Z(k, p)] + hold)
    T = [pool.id(('ax', k, t)) for t in range(len(axioms))]; R = pool.id(('res', k)); W = pool.id(('weak', k))
    if k == 0: cl.append([-R]); cl.append([-W])
    cl.append(T + [R, W])
    if k < len(axioms): cl.append([T[k]])
    else: cl.append([R, W])
    for t, A in enumerate(axioms):
        for g in eqs: cl.append([-T[t], E(k, g) if g in A else -E(k, g)])
    if k > 0:
        ws = [pool.id(('w', k, i)) for i in range(k)]
        cl.append([-W] + ws)
        for i in range(k):
            for p in pts: cl.append([-ws[i], -Z(k, p), Z(i, p)])
        a = [pool.id(('a', k, i)) for i in range(k)]; c = [pool.id(('c', k, i)) for i in range(k)]
        pv = [pool.id(('pv', k, f)) for f in forms]
        cl.append([-R] + a); cl.append([-R] + c); cl.append([-R] + pv)
        for lits in (a, c, pv):
            for x, y in itertools.combinations(lits, 2): cl.append([-x, -y])
        for i in range(k):
            for fi, f in enumerate(forms):
                cl.append([-R, -a[i], -pv[fi], E(i, (f, 0))]); cl.append([-R, -c[i], -pv[fi], E(i, (f, 1))])
        for g in eqs:
            Ag = pool.id(('A', k, g)); Cg = pool.id(('C', k, g))
            for i in range(k):
                cl.append([-a[i], -Ag, E(i, g)]); cl.append([-a[i], Ag, -E(i, g)])
                cl.append([-c[i], -Cg, E(i, g)]); cl.append([-c[i], Cg, -E(i, g)])
            f, b = g; fi = forms.index(f)
            # e[k][g] <-> (Ag and not(b==0 and pv f)) or (Cg and not(b==1 and pv f))
            ka = [Ag] + ([-pv[fi]] if b == 0 else []); kc = [Cg] + ([-pv[fi]] if b == 1 else [])
            u = pool.id(('ua', k, g)); w2 = pool.id(('uc', k, g))
            cl.append([-u] + [x for x in ka][:1]); 
            for x in ka: cl.append([-u, x])
            cl.append([u] + [-x for x in ka])
            for x in kc: cl.append([-w2, x])
            cl.append([w2] + [-x for x in kc])
            cl.append([-R, -E(k, g), u, w2]); cl.append([-R, E(k, g), -u]); cl.append([-R, E(k, g), -w2])
for g in eqs: cl.append([-E(N - 1, g)])
print('vars', pool.top, 'clauses', len(cl), flush=True)
s = Solver(name='cadical153', bootstrap_with=cl)
r = s.solve(); print('SAT' if r else 'UNSAT', flush=True)
if r:
    mdl = set(x for x in s.get_model() if x > 0)
    def show(k):
        return ' | '.join('%s=%d' % ('+'.join('x%d%d' % V[q] for q in range(nv) if f >> q & 1), b) for (f, b) in eqs if E(k, (f, b)) in mdl)
    for k in range(N):
        kind = [t for t in range(len(axioms)) if pool.id(('ax', k, t)) in mdl]
        if pool.id(('res', k)) in mdl:
            a = [i for i in range(k) if pool.id(('a', k, i)) in mdl]; c = [i for i in range(k) if pool.id(('c', k, i)) in mdl]
            f = [f for f in forms if pool.id(('pv', k, f)) in mdl]
            print(k, 'res', a, c, bin(f[0]), ':', show(k))
        elif pool.id(('weak', k)) in mdl:
            print(k, 'weak', [i for i in range(k) if pool.id(('w', k, i)) in mdl], ':', show(k))
        else: print(k, 'ax', kind, ':', show(k))
