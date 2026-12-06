#!/usr/bin/env python3
"""L-clb-709: MaxSAT (pysat RC2) for the union of three CLOSE split families.
Is there an independent set of size >= 151? Hard clauses: no edge inside the
set. Soft clauses: prefer each vertex in. RC2 maximises the number selected.
"""
import itertools, sys
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

FOUR = [sum(1 << i for i in c) for c in itertools.combinations(range(11), 4)]
FIDX = {s: i for i, s in enumerate(FOUR)}
verts = []
for x in FOUR:
    for w in FOUR:
        if x & w == 0:
            verts.append((x, w))
n = len(verts)
pos = {v: i for i, v in enumerate(verts)}
Xbit = [0] * len(FOUR)
Wbit = [0] * len(FOUR)
for i, (x, w) in enumerate(verts):
    Xbit[FIDX[x]] |= (1 << i)
    Wbit[FIDX[w]] |= (1 << i)
meet1 = [[v for v in FOUR if bin(u & v).count("1") == 1] for u in FOUR]
adj = [0] * n
for i, (x, w) in enumerate(verts):
    a = 0
    for v in meet1[FIDX[w]]:
        a |= Xbit[FIDX[v]]
    for v in meet1[FIDX[x]]:
        a |= Wbit[FIDX[v]]
    adj[i] = a

def split_family(A):
    B = ((1 << 11) - 1) ^ A
    F = []
    for (x, w) in verts:
        if (x & ~A) == 0 and (w & ~B) == 0:
            F.append(pos[(x, w)])
        elif (x & ~B) == 0 and (w & ~A) == 0:
            F.append(pos[(x, w)])
    return F

def bits(mask):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb

A0 = sum(1 << i for i in range(5))
A_close1 = sum(1 << i for i in [0, 1, 2, 3, 5])
A_close2 = sum(1 << i for i in [0, 1, 2, 3, 6])
U = []
seen = set()
for A in (A0, A_close1, A_close2):
    for v in split_family(A):
        if v not in seen:
            seen.add(v)
            U.append(v)
print("three close splits: |U| =", len(U), flush=True)
var = {v: i + 1 for i, v in enumerate(U)}
wcnf = WCNF()
Uset = set(U)
nedges = 0
for u in U:
    for w in bits(adj[u]):
        if w in Uset and w > u:
            wcnf.append([-var[u], -var[w]])
            nedges += 1
print("hard edge clauses:", nedges, flush=True)
for v in U:
    wcnf.append([var[v]], weight=1)
print("solving with RC2...", flush=True)
with RC2(wcnf) as rc2:
    model = rc2.compute()
    print("RC2 cost (vertices NOT selected):", rc2.cost, flush=True)
    best = len(U) - rc2.cost
    print("max independent set in union =", best, flush=True)
    if best >= 151:
        chosen = [v for v in U if var[v] in model]
        print("FOUND >= 151:", len(chosen), flush=True)
        with open("found151.txt", "w") as f:
            for v in chosen:
                xx, ww = verts[v]
                f.write("%d %d\n" % (xx, ww))
