#!/usr/bin/env python3
"""L-clb-709: what is alpha(N(v)) for a vertex v in the split family F?
If alpha(N(v)) <= 49 for all v, then a counting argument gives alpha <= 150:
  for any independent T and any split family F: each u in T\\F has >= 50
  neighbours in F (all in F\\T), while each w in F\\T has <= 49 neighbours
  in T, so 50|T\\F| <= 49|F\\T|, hence |T| <= 150.
Here: estimate alpha(N(v)) by greedy + iterated local search, and bound it
above by a greedy clique cover of N(v).
"""
import itertools, random, time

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

# v in F(A={0..4}, B={5..10}): x0={0,1,2,3}, w0={4,5,6,7}
x0 = sum(1 << i for i in range(4))
w0 = sum(1 << i for i in range(4, 8))
v = pos[(x0, w0)]
Nv = [u for u in range(n) if (adj[v] >> u) & 1]
print("|N(v)| =", len(Nv), flush=True)
# map N(v) to local indices for bitsets
loc = {u: i for i, u in enumerate(Nv)}
m = len(Nv)
ladj = [0] * m
for i, u in enumerate(Nv):
    a = 0
    for j, w2 in enumerate(Nv):
        if (adj[u] >> w2) & 1:
            a |= (1 << j)
    ladj[i] = a
print("local adjacency built", flush=True)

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
print("greedy:", len(best), flush=True)
for trial in range(300):
    order = list(range(m))
    rng.shuffle(order)
    S = greedy(order)
    if len(S) > len(best):
        best = S
        print("trial", trial, "->", len(S), flush=True)
print("best greedy over 300 restarts:", len(best), flush=True)

# (1,2)-swap local improvement
def local_improve(S):
    S = set(S)
    sel = 0
    for i in S:
        sel |= (1 << i)
    changed = True
    while changed:
        changed = False
        # add free vertices
        blocked = sel
        mm = sel
        while mm:
            lsb = mm & -mm
            blocked |= ladj[lsb.bit_length() - 1]
            mm ^= lsb
        free = (~blocked) & ((1 << m) - 1)
        while free:
            lsb = free & -free
            i = lsb.bit_length() - 1
            S.add(i); sel |= (1 << i); changed = True
            free ^= lsb
        if changed:
            continue
        for vv in list(S):
            sel2 = sel & ~(1 << vv)
            blocked2 = sel2
            mm = sel2
            while mm:
                lsb = mm & -mm
                blocked2 |= ladj[lsb.bit_length() - 1]
                mm ^= lsb
            free2 = (~blocked2) & ((1 << m) - 1)
            cands = [i for i in range(m)
                     if (free2 >> i) & 1 and (ladj[i] >> vv) & 1]
            done = False
            for a_i in range(len(cands)):
                for b_i in range(a_i + 1, len(cands)):
                    u1, u2 = cands[a_i], cands[b_i]
                    if not (ladj[u1] >> u2) & 1:
                        S.discard(vv); sel &= ~(1 << vv)
                        S.add(u1); S.add(u2); sel |= (1 << u1) | (1 << u2)
                        changed = True; done = True
                        break
                if done:
                    break
            if done:
                break
    return sorted(S)

S2 = local_improve(best)
print("after local improve:", len(S2), flush=True)

# ILS: perturb + refill + improve
bestS = S2
for it in range(30):
    k = rng.choice([1, 2, 3, 5, 8])
    S = set(bestS)
    for vv in rng.sample(sorted(S), min(k, len(S))):
        S.discard(vv)
    # greedy refill (random order)
    sel = 0
    for i in S:
        sel |= (1 << i)
    order = [i for i in range(m) if not (sel >> i) & 1]
    rng.shuffle(order)
    for i in order:
        if not (ladj[i] & sel):
            S.add(i); sel |= (1 << i)
    S = local_improve(sorted(S))
    if len(S) > len(bestS):
        bestS = S
        print("ILS iter", it, "->", len(S), flush=True)
print("ILS best alpha(N(v)) >=", len(bestS), flush=True)

# greedy clique cover of N(v) (upper bound on alpha): repeatedly take a
# greedy clique in the remaining graph
rem = (1 << m) - 1
ncliques = 0
t0 = time.time()
while rem:
    # greedy clique: start from lowest set bit, extend greedily
    cand = rem
    C = 0
    while cand:
        lsb = cand & -cand
        i = lsb.bit_length() - 1
        C |= (1 << i)
        cand &= ladj[i]
        cand &= ~(1 << i)
    rem &= ~C
    ncliques += 1
    if ncliques % 10 == 0:
        print("clique cover: %d cliques, remaining %d (%.0fs)"
              % (ncliques, bin(rem).count("1"), time.time() - t0), flush=True)
print("greedy clique cover of N(v): %d cliques => alpha(N(v)) <= %d"
      % (ncliques, ncliques), flush=True)
