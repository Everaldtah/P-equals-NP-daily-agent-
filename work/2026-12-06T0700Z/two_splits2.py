#!/usr/bin/env python3
"""L-clb-709: exact max independent set inside the union of TWO split families
(fast version: neighbour masks via big-int AND).
Each split family F(A,B) is independent, so the induced subgraph on F1 ∪ F2
is bipartite. MaxIS = |V| - max matching (Konig). If any pair gives >= 151,
L-clb-709 is false.
"""
import itertools, sys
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

splits = [split_family(sum(1 << i for i in c))
          for c in itertools.combinations(range(11), 5)]
masks = []
for F in splits:
    m = 0
    for v in F:
        m |= (1 << v)
    masks.append(m)
print("splits:", len(splits), flush=True)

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

best = 150
bestpair = None
count = 0
for i in range(len(splits)):
    Fi = splits[i]
    seti = set(Fi)
    for j in range(i + 1, len(splits)):
        Fj = splits[j]
        setj = set(Fj)
        only_i = [v for v in Fi if v not in setj]
        only_j = [v for v in Fj if v not in seti]
        inter = len(Fi) - len(only_i)
        V = len(only_i) + len(only_j) + inter
        mask_j = 0
        for v in only_j:
            mask_j |= (1 << v)
        right_index = {v: k for k, v in enumerate(only_j)}
        adjL = []
        for u in only_i:
            nb = adj[u] & mask_j
            adjL.append([right_index[w] for w in bits(nb)])
        m = hopcroft_karp(adjL, len(only_i), len(only_j))
        alpha = V - m
        count += 1
        if alpha > best:
            best = alpha
            bestpair = (i, j, inter)
            print("new best: alpha =", alpha, "splits", i, j, "overlap", inter,
                  flush=True)
        if alpha >= 151:
            print("FOUND >= 151 in union of splits", i, j, flush=True)
            sys.exit(0)
    if i % 50 == 0:
        print("... splits done:", i, "best so far:", best, flush=True)
print("pairs checked:", count, "best alpha in a two-split union:", best,
      "pair:", bestpair, flush=True)
