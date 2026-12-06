# SAT: is there a resolution refutation of PHP(m,n) with at most L derived lines? (axioms free, all available)
import sys, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc
m, n, L = map(int, sys.argv[1:4])
V = [(i, j) for i in range(m) for j in range(n)]; vi = {x: k for k, x in enumerate(V)}; NV = len(V)
ax = [[(vi[(i, j)], 1) for j in range(n)] for i in range(m)]
ax += [[(vi[(i, j)], 0), (vi[(k, j)], 0)] for j in range(n) for i in range(m) for k in range(i + 1, m)]
A = len(ax); cnt = [0]
def nv(): cnt[0] += 1; return cnt[0]
cl = []
# line literal vars: lines 0..A-1 axioms (constants), A..A+L-1 derived
pos = {}; neg = {}
T = nv(); cl.append([T])
for a, c in enumerate(ax):
    for u in range(NV):
        pos[a, u] = T if (u, 1) in c else -T
        neg[a, u] = T if (u, 0) in c else -T
for k in range(A, A + L):
    for u in range(NV): pos[k, u] = nv(); neg[k, u] = nv()
def equiv_or(r, xs):  # r <-> OR xs
    cl.append([-r] + xs)
    for x in xs: cl.append([r, -x])
for k in range(A, A + L):
    s1 = [nv() for _ in range(k)]; s2 = [nv() for _ in range(k)]; pv = [nv() for _ in range(NV)]
    cl.extend(CardEnc.equals(s1, 1, top_id=cnt[0]).clauses); cnt[0] = max(cnt[0], max(abs(x) for c in cl for x in c))
    cl.extend(CardEnc.equals(s2, 1, top_id=cnt[0]).clauses); cnt[0] = max(cnt[0], max(abs(x) for c in cl for x in c))
    cl.extend(CardEnc.equals(pv, 1, top_id=cnt[0]).clauses); cnt[0] = max(cnt[0], max(abs(x) for c in cl for x in c))
    # gathered literal of premise1 / premise2 per var
    P1 = {}; N1 = {}; P2 = {}; N2 = {}
    for u in range(NV):
        for D, src, sel in ((P1, pos, s1), (N1, neg, s1), (P2, pos, s2), (N2, neg, s2)):
            g = nv(); D[u] = g
            for a in range(k):
                cl.append([-sel[a], -src[a, u], g]); cl.append([-sel[a], src[a, u], -g])
    for u in range(NV):
        cl.append([-pv[u], P1[u]]); cl.append([-pv[u], N2[u]])
        # pos[k,u] <-> (not pv[u] and P1) or P2 ; neg[k,u] <-> N1 or (not pv[u] and N2)
        t = nv(); cl += [[-t, -pv[u]], [-t, P1[u]], [t, pv[u], -P1[u]]]; equiv_or(pos[k, u], [t, P2[u]])
        t = nv(); cl += [[-t, -pv[u]], [-t, N2[u]], [t, pv[u], -N2[u]]]; equiv_or(neg[k, u], [N1[u], t])
last = A + L - 1
for u in range(NV): cl.append([-pos[last, u]]); cl.append([-neg[last, u]])
s = Solver(name='cd19', bootstrap_with=cl)
r = s.solve(); print(m, n, L, 'SAT' if r else 'UNSAT')
