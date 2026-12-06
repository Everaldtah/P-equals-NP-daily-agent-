#!/usr/bin/env python3
"""L-clb-709: group vertices outside S150 by their exact neighbour-mask N_S
inside S150. A (k,k+1)-swap removing R and adding A needs N_S(a) subset of R
for all a in A; since min |N_S| = 9, any improving swap needs k >= 9, and for
k = 9 every added vertex must have N_S(a) == R exactly. So: look for masks R
of size 9 with many vertices, and check whether any such group contains a
large independent set (10+ would give a (9,10)-swap -> 151).
Also report the full |N_S| distribution and the largest groups.
"""
import itertools
from collections import defaultdict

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

A = sum(1 << i for i in range(5))
B = sum(1 << i for i in range(5, 11))
S150 = []
for (x, w) in verts:
    if (x & ~A) == 0 and (w & ~B) == 0:
        S150.append(pos[(x, w)])
    elif (x & ~B) == 0 and (w & ~A) == 0:
        S150.append(pos[(x, w)])
Sset = set(S150)
Spos = {v: k for k, v in enumerate(S150)}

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

from collections import Counter
dist = Counter(bin(m).count("1") for m in NS.values())
print("|N_S| distribution:", sorted(dist.items()))

groups = defaultdict(list)
for u, m in NS.items():
    groups[m].append(u)
sizes = sorted(((len(v), k) for k, v in groups.items()), reverse=True)
print("number of distinct N_S masks:", len(groups))
print("largest groups (size, |mask|):", [(s, bin(k).count("1")) for s, k in sizes[:15]])

def max_indep_greedy(cands):
    """greedy + local search for the largest independent set within cands."""
    best = []
    import random
    rng = random.Random(1)
    for _ in range(300):
        order = list(cands)
        rng.shuffle(order)
        sel = 0
        S = []
        for i in order:
            if not (adj[i] & sel):
                sel |= (1 << i)
                S.append(i)
        if len(S) > len(best):
            best = S
    return best

# for each mask of size 9 with a large group, find the largest independent set
best_overall = []
for size, mask in sizes:
    if bin(mask).count("1") != 9:
        continue
    if size < 5:
        break
    cands = groups[mask]
    ind = max_indep_greedy(cands)
    print("mask size 9, group %d -> max indep found %d" % (size, len(ind)))
    if len(ind) > len(best_overall):
        best_overall = ind
print("best independent set inside a single N_S=9 group:", len(best_overall))
print("=> a (9,10)-swap needs an independent 10-set in one such group: %s"
      % ("FOUND" if len(best_overall) >= 10 else "not found"))
