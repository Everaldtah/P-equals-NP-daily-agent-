#!/usr/bin/env python3
"""L-clb-709: test the matching-cover claim on a LARGE non-split independent
set: the 122-set found inside N(v) for v in a split family. For each of the
462 splits F, check whether the conflicts between T\\F and F\\T match T\\F
into F\\T (Hall). If the claim held for all F, it would prove |T| <= 150.
"""
import itertools, random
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

def bits(mask):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb

def split_family(A):
    B = ((1 << 11) - 1) ^ A
    F = []
    for (x, w) in verts:
        if (x & ~A) == 0 and (w & ~B) == 0:
            F.append(pos[(x, w)])
        elif (x & ~B) == 0 and (w & ~A) == 0:
            F.append(pos[(x, w)])
    return F

# rebuild a large independent set inside N(v), v = ({0,1,2,3},{4,5,6,7})
x0 = sum(1 << i for i in range(4))
w0 = sum(1 << i for i in range(4, 8))
v = pos[(x0, w0)]
Nv = [u for u in range(n) if (adj[v] >> u) & 1]
loc = {u: i for i, u in enumerate(Nv)}
m = len(Nv)
ladj = [0] * m
for i, u in enumerate(Nv):
    a = 0
    for j, w2 in enumerate(Nv):
        if (adj[u] >> w2) & 1:
            a |= (1 << j)
    ladj[i] = a

def greedy(order):
    sel = 0
    S = []
    for i in order:
        if not (ladj[i] & sel):
            sel |= (1 << i)
            S.append(i)
    return S

rng = random.Random(3)
best = greedy(list(range(m)))
for trial in range(300):
    order = list(range(m))
    rng.shuffle(order)
    S = greedy(order)
    if len(S) > len(best):
        best = S
T = [Nv[i] for i in best]
print("large non-split independent set T, |T| =", len(T), flush=True)
# sanity: T independent in G
sel = 0
for u in T:
    assert not (adj[u] & sel)
    sel |= (1 << u)
print("T verified independent", flush=True)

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
            for w in adjL[u]:
                pu = pairV[w]
                if pu == -1:
                    found = True
                elif dist[pu] == INF:
                    dist[pu] = dist[u] + 1
                    q.append(pu)
        return found

    def dfs(u):
        for w in adjL[u]:
            pu = pairV[w]
            if pu == -1 or (dist[pu] == dist[u] + 1 and dfs(pu)):
                pairU[u] = w
                pairV[w] = u
                return True
        dist[u] = INF
        return False

    matching = 0
    while bfs():
        for u in range(nL):
            if pairU[u] == -1 and dfs(u):
                matching += 1
    return matching

splits = [split_family(sum(1 << i for i in c))
          for c in itertools.combinations(range(11), 5)]
setT = set(T)
fails = []
worst = None
for si, F in enumerate(splits):
    setF = set(F)
    TmF = [u for u in T if u not in setF]
    FmT = [u for u in F if u not in setT]
    mask_F = 0
    for w in FmT:
        mask_F |= (1 << w)
    right_index = {w: kk for kk, w in enumerate(FmT)}
    adjL = []
    for u in TmF:
        nb = adj[u] & mask_F
        adjL.append([right_index[w] for w in bits(nb)])
    mm = hopcroft_karp(adjL, len(TmF), len(FmT))
    if mm < len(TmF):
        fails.append((si, len(TmF), len(FmT), mm))
    if worst is None or len(TmF) - mm > worst[0]:
        worst = (len(TmF) - mm, si, len(TmF), mm)
print("matching-cover failures over 462 splits:", len(fails), fails[:5],
      flush=True)
print("worst deficit (|T\\F| - matching):", worst, flush=True)
