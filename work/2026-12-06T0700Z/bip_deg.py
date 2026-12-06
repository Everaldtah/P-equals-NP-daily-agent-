#!/usr/bin/env python3
"""L-clb-709: degree structure of the bipartite conflict graph between two
split families. If it is regular, Hall gives the perfect matching, and the
same regularity might hold for (T\\F, F\\T) for general independent T.
Also test the matching-cover hypothesis for random independent sets T.
"""
import itertools, random
from collections import deque, Counter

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
F0 = split_family(A0)
set0 = set(F0)
for k in (0, 2, 4):
    A1_elems = list(range(k)) + list(range(5, 5 + (5 - k)))
    A1 = sum(1 << i for i in A1_elems)
    F1 = split_family(A1)
    set1 = set(F1)
    only_0 = [v for v in F0 if v not in set1]
    only_1 = [v for v in F1 if v not in set0]
    mask_1 = 0
    for v in only_1:
        mask_1 |= (1 << v)
    mask_0 = 0
    for v in only_0:
        mask_0 |= (1 << v)
    deg0 = Counter(bin(adj[u] & mask_1).count("1") for u in only_0)
    deg1 = Counter(bin(adj[u] & mask_0).count("1") for u in only_1)
    print("k=%d: degrees F0\\F1 -> F1\\F0: %s" % (k, sorted(deg0.items())))
    print("k=%d: degrees F1\\F0 -> F0\\F1: %s" % (k, sorted(deg1.items())))

# ---- matching-cover hypothesis for random independent sets T ----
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

def greedy_is(order):
    sel = 0
    S = []
    for i in order:
        if not (adj[i] & sel):
            sel |= (1 << i)
            S.append(i)
    return S

rng = random.Random(11)
splits = [split_family(sum(1 << i for i in c))
          for c in itertools.combinations(range(11), 5)]
print("testing matching-cover for random greedy independent sets T vs splits F")
fails = 0
for trial in range(12):
    order = list(range(n))
    rng.shuffle(order)
    T = greedy_is(order)
    F = splits[rng.randrange(len(splits))]
    setF = set(F)
    setT = set(T)
    TmF = [v for v in T if v not in setF]
    FmT = [v for v in F if v not in setT]
    mask_F = 0
    for v in FmT:
        mask_F |= (1 << v)
    right_index = {v: kk for kk, v in enumerate(FmT)}
    adjL = []
    for u in TmF:
        nb = adj[u] & mask_F
        adjL.append([right_index[w] for w in bits(nb)])
    m = hopcroft_karp(adjL, len(TmF), len(FmT))
    covers = (m == len(TmF))
    print("trial %d: |T|=%d, |T\\F|=%d, |F\\T|=%d, matching=%d, covers=%s"
          % (trial, len(T), len(TmF), len(FmT), m, covers))
    if not covers:
        fails += 1
print("matching-cover failures:", fails, "of 12")
