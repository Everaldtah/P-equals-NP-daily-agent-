#!/usr/bin/env python3
"""L-clb-709: exact max independent set inside the union of TWO split families.
Key symmetry: S_11 acts transitively on ordered pairs of 5-sets (A, A') with
a given |A cap A'| = k, so the max IS in F(A,B) u F(A',B') depends only on
k in {0,1,2,3,4}. Five Hopcroft-Karp computations suffice.
"""
import itertools
from collections import deque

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

def hopcroft_karp(adjL, nL, nR):
    INF = 10 ** 9
    pairU = [-1] * nL
    pairV = [-1] * nR
    dist = [0] * nL

    def bfs():
        q = deque()
        for u in range(nL):
            if pairU[u] == -1:
                dist[u] = 0
                q.append(u)
            else:
                dist[u] = INF
        found = False
        while q:
            u = q.popleft()
            for v in adjL[u]:
                pu = pairV[v]
                if pu == -1:
                    found = True
                elif dist[pu] == INF:
                    dist[pu] = dist[u] + 1
                    q.append(pu)
        return found

    def dfs(u):
        for v in adjL[u]:
            pu = pairV[v]
            if pu == -1 or (dist[pu] == dist[u] + 1 and dfs(pu)):
                pairU[u] = v
                pairV[v] = u
                return True
        dist[u] = INF
        return False

    matching = 0
    while bfs():
        for u in range(nL):
            if pairU[u] == -1 and dfs(u):
                matching += 1
    return matching

def bits(mask):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb

A0 = sum(1 << i for i in range(5))          # {0,1,2,3,4}
F0 = split_family(A0)
set0 = set(F0)
print("F0 size:", len(F0), flush=True)
for k in range(0, 5):
    # A' shares k elements with A0: take first k of A0, rest from B0
    A1_elems = list(range(k)) + list(range(5, 5 + (5 - k)))
    A1 = sum(1 << i for i in A1_elems)
    assert bin(A0 & A1).count("1") == k
    F1 = split_family(A1)
    set1 = set(F1)
    only_0 = [v for v in F0 if v not in set1]
    only_1 = [v for v in F1 if v not in set0]
    inter = len(F0) - len(only_0)
    V = len(only_0) + len(only_1) + inter
    mask_1 = 0
    for v in only_1:
        mask_1 |= (1 << v)
    right_index = {v: kk for kk, v in enumerate(only_1)}
    adjL = []
    for u in only_0:
        nb = adj[u] & mask_1
        adjL.append([right_index[w] for w in bits(nb)])
    m = hopcroft_karp(adjL, len(only_0), len(only_1))
    alpha = V - m
    print("k = |A cap A'| = %d: |F0 \\ F1| = %d, |F1 \\ F0| = %d, overlap = %d, "
          "max matching = %d, max IS in union = %d"
          % (k, len(only_0), len(only_1), inter, m, alpha), flush=True)
