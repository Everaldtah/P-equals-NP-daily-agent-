#!/usr/bin/env python3
"""L-clb-709: spectrum of the conflict graph via its 330x330 matrix form,
and the Hoffman bound alpha <= n * (-lam_min) / (lam_max - lam_min).

Vertices (x,w): disjoint 4-sets of an 11-set. Adjacency:
(A v)_{(x,w)} = sum_{q: |x & w_q|=1} v_q + sum_{q: |x_q & w|=1} v_q
                - sum_{q: both} v_q.
With M[x,w] = v, P[u,v] = 1 iff |FOUR[u] & FOUR[v]| == 1:
  t1 = P @ M.sum(axis=0)          (depends on x)
  t2 = P @ M.sum(axis=1)          (depends on w)
  S  = P @ M @ P ;  both-term[x,w] = S[w,x]
  Av[x,w] = t1[x] + t2[w] - S[w,x]
"""
import itertools
import numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh

FOUR = [sum(1 << i for i in c) for c in itertools.combinations(range(11), 4)]
FIDX = {s: i for i, s in enumerate(FOUR)}
m = len(FOUR)
print("4-sets:", m)

P = np.zeros((m, m))
for i, u in enumerate(FOUR):
    for j, v in enumerate(FOUR):
        if bin(u & v).count("1") == 1:
            P[i, j] = 1.0
print("P built, row sums:", np.unique(P.sum(axis=1)))

# compressed vertex index
idx = -np.ones((m, m), dtype=np.int64)
verts = []
for xi, x in enumerate(FOUR):
    for wi, w in enumerate(FOUR):
        if x & w == 0:
            idx[xi, wi] = len(verts)
            verts.append((xi, wi))
n = len(verts)
print("vertices:", n)
xi_arr = np.array([v[0] for v in verts])
wi_arr = np.array([v[1] for v in verts])

def matvec(v):
    M = np.zeros((m, m))
    M[xi_arr, wi_arr] = v
    g = M.sum(axis=0)
    h = M.sum(axis=1)
    t1 = P @ g
    t2 = P @ h
    S = P @ M @ P
    Av = t1[:, None] + t2[None, :] - S.T
    return Av[xi_arr, wi_arr]

# sanity: symmetry <u, Av> == <Au, v>
rng = np.random.default_rng(0)
u = rng.normal(size=n); w = rng.normal(size=n)
print("symmetry check:", abs(u @ matvec(w) - matvec(u) @ w))

# degree check: A @ ones should be 7448 everywhere
print("degree check:", np.unique(matvec(np.ones(n))))

Aop = LinearOperator((n, n), matvec=matvec, rmatvec=matvec, dtype=float)
print("largest eigenvalues:")
lam_max, _ = eigsh(Aop, k=3, which="LA", tol=1e-6, maxiter=300)
print(sorted(lam_max))
print("smallest eigenvalues:")
lam_min, _ = eigsh(Aop, k=3, which="SA", tol=1e-6, maxiter=500)
print(sorted(lam_min))

lmax = max(lam_max); lmin = min(lam_min)
hoff = n * (-lmin) / (lmax - lmin) if lmin < 0 else float("inf")
print("lambda_max = %.4f  lambda_min = %.4f" % (lmax, lmin))
print("Hoffman bound: alpha <= %.4f" % hoff)
