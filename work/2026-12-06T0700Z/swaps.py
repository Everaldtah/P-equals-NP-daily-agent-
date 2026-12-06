#!/usr/bin/env python3
"""L-clb-709: (k,k+1)-swap search from the 150 split construction.
For u not in S150, N_S(u) = neighbours of u inside S150 (as a 150-bit mask).
A (k,k+1)-swap removing R (|R|=k) and adding A (|A|=k+1) needs A independent
and N_S(a) subset of R for every a in A.
"""
import itertools, time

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
print("graph built", flush=True)

A = sum(1 << i for i in range(5))
B = sum(1 << i for i in range(5, 11))
S150 = []
for (x, w) in verts:
    if (x & ~A) == 0 and (w & ~B) == 0:
        S150.append(pos[(x, w)])
    elif (x & ~B) == 0 and (w & ~A) == 0:
        S150.append(pos[(x, w)])
assert len(S150) == 150
Sset = set(S150)
Spos = {v: k for k, v in enumerate(S150)}  # vertex -> position in S150

# N_S(u) for u not in S150, as 150-bit mask over positions
NS = {}
for u in range(n):
    if u in Sset:
        continue
    m = 0
    a = adj[u]
    for v in S150:
        if (a >> v) & 1:
            m |= (1 << Spos[v])
    NS[u] = m
print("NS computed; |N_S| distribution:",
      {k: sum(1 for m in NS.values() if bin(m).count("1") == k)
       for k in range(0, 9)}, flush=True)

def indep_tuple(cands):
    """find an independent set of size `need` among cands (list), or None."""
    return None

def find_indep(cands, need):
    """backtracking search for an independent set of size `need` in cands."""
    # order candidates; simple DFS with adjacency bitmask over candidate indices
    c = len(cands)
    if c < need:
        return None
    # adjacency within cands (as bitmask over positions in cands)
    cadj = [0] * c
    for i in range(c):
        for j in range(i + 1, c):
            if (adj[cands[i]] >> cands[j]) & 1:
                cadj[i] |= (1 << j)
                cadj[j] |= (1 << i)
    # DFS: pick first available vertex, branch include/exclude
    avail = (1 << c) - 1
    def dfs(av, chosen):
        if len(chosen) == need:
            return chosen
        if bin(av).count("1") + len(chosen) < need:
            return None
        # pick lowest set bit
        i = (av & -av).bit_length() - 1
        # include i
        r = dfs(av & ~cadj[i] & ~(1 << i), chosen + [cands[i]])
        if r:
            return r
        # exclude i
        return dfs(av & ~(1 << i), chosen)
    return dfs(avail, [])

t0 = time.time()
# (2,3)-swaps
found = []
for v1, v2 in itertools.combinations(range(150), 2):
    Rmask = (1 << v1) | (1 << v2)
    cands = [u for u, m in NS.items() if m and (m & ~Rmask) == 0]
    if len(cands) < 3:
        continue
    r = find_indep(cands, 3)
    if r:
        found.append((v1, v2, r))
        print("(2,3)-swap found:", v1, v2, r, flush=True)
print("(2,3)-swaps:", len(found), "in %.0fs" % (time.time() - t0), flush=True)

# (3,4)-swaps
t0 = time.time()
found3 = []
cnt = 0
for trip in itertools.combinations(range(150), 3):
    cnt += 1
    Rmask = (1 << trip[0]) | (1 << trip[1]) | (1 << trip[2])
    cands = [u for u, m in NS.items() if m and (m & ~Rmask) == 0]
    if len(cands) < 4:
        continue
    r = find_indep(cands, 4)
    if r:
        found3.append((trip, r))
        print("(3,4)-swap found:", trip, r, flush=True)
        break
print("(3,4)-swaps:", len(found3), "checked %d triples in %.0fs"
      % (cnt, time.time() - t0), flush=True)
