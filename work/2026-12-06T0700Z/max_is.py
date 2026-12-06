#!/usr/bin/env python3
"""L-clb-709: max independent set of yes-pairs (x,w), |x|=|w|=4, x,w disjoint
subsets of an 11-set. Conflict p~q iff |x_p & w_q| == 1 or |x_q & w_p| == 1.
Target: independent set of size >= 151 (would falsify L-clb-709), or evidence
the max is 150 (the 5/6 split construction).
"""
import itertools, random, sys, time

N = 11
ELEMS = list(range(N))

def subsets(k):
    return [sum(1 << i for i in c) for c in itertools.combinations(ELEMS, k)]

FOUR = subsets(4)
FOUR_IDX = {s: i for i, s in enumerate(FOUR)}

# vertices: (x, w) disjoint 4-sets
verts = []
for x in FOUR:
    for w in FOUR:
        if x & w == 0:
            verts.append((x, w))
n = len(verts)
print("vertices:", n)
assert n == 11550

# bitsets: Xbit[u] = vertices with x == u ; Wbit[u] = vertices with w == u
Xbit = [0] * len(FOUR)
Wbit = [0] * len(FOUR)
for i, (x, w) in enumerate(verts):
    Xbit[FOUR_IDX[x]] |= (1 << i)
    Wbit[FOUR_IDX[w]] |= (1 << i)

# for each 4-set u, list of 4-sets meeting u in exactly 1 element
meet1 = []
for u in FOUR:
    lst = []
    for v in FOUR:
        if bin(u & v).count("1") == 1:
            lst.append(v)
    meet1.append(lst)
print("meet1 size per set:", len(meet1[0]))

t0 = time.time()
adj = [0] * n
for i, (x, w) in enumerate(verts):
    a = 0
    for v in meet1[FOUR_IDX[w]]:   # x_j meets w in exactly 1
        a |= Xbit[FOUR_IDX[v]]
    for v in meet1[FOUR_IDX[x]]:   # w_j meets x in exactly 1
        a |= Wbit[FOUR_IDX[v]]
    adj[i] = a
print("adj built in %.1fs" % (time.time() - t0))
deg = [bin(a).count("1") for a in adj]
print("degree min/max:", min(deg), max(deg))

def is_independent(S):
    Sset = set(S)
    for i in S:
        if adj[i] & sum(1 << j for j in Sset if j != i):
            return False
    return True

def check_set(pairs):
    """pairs: list of (xmask, wmask); return True if independent."""
    idx = []
    pos = {v: i for i, v in enumerate(verts)}
    for p in pairs:
        idx.append(pos[p])
    sel = 0
    for i in idx:
        if adj[i] & sel:
            return False, idx
        sel |= (1 << i)
    return True, idx

# --- the 5/6 split construction: A = {0..4}, B = {5..10} ---
A = sum(1 << i for i in range(5))
B = sum(1 << i for i in range(5, 11))
fam = []
for x in FOUR:
    for w in FOUR:
        if x & w:
            continue
        if (x & ~A) == 0 and (w & ~B) == 0:
            fam.append((x, w))
        elif (x & ~B) == 0 and (w & ~A) == 0:
            fam.append((x, w))
print("split construction size:", len(fam))
ok, _ = check_set(fam)
print("split construction independent:", ok)

# --- greedy randomized independent set ---
def greedy(order):
    sel = 0
    S = []
    for i in order:
        if not (adj[i] & sel):
            sel |= (1 << i)
            S.append(i)
    return S

best = list(range(n))  # placeholder
best = greedy(list(range(n)))
print("greedy identity order:", len(best))
rng = random.Random(12345)
bestS = best
for trial in range(200):
    order = list(range(n))
    rng.shuffle(order)
    S = greedy(order)
    if len(S) > len(bestS):
        bestS = S
        print("trial", trial, "greedy improved:", len(S))
print("best greedy over 200 restarts:", len(bestS))

# --- local search from best: (1,2)-swap improvement ---
# candidates: vertices not in S with exactly one neighbour in S
def local_improve(S, rounds=2000):
    S = set(S)
    sel = 0
    for i in S:
        sel |= (1 << i)
    improved = True
    it = 0
    while improved and it < rounds:
        improved = False
        it += 1
        # try add: vertex with no neighbour in S
        for i in range(n):
            if i in S:
                continue
            if not (adj[i] & sel):
                S.add(i); sel |= (1 << i); improved = True
        # try (1,2)-swap: remove v in S, add two vertices u1,u2 outside,
        # both adjacent only to v within S, and non-adjacent to each other
        for v in list(S):
            # candidates adjacent to v (in S only via v) and not adjacent to other S members
            others = sel & ~(1 << v)
            cands = [i for i in range(n)
                     if i not in S and (adj[i] & others) == 0 and (adj[i] >> v) & 1]
            # among cands, find a non-adjacent pair
            found = None
            for a_i in range(len(cands)):
                for b_i in range(a_i + 1, len(cands)):
                    u1, u2 = cands[a_i], cands[b_i]
                    if not (adj[u1] >> u2) & 1:
                        found = (u1, u2)
                        break
                if found:
                    break
            if found:
                u1, u2 = found
                S.discard(v); sel &= ~(1 << v)
                S.add(u1); S.add(u2); sel |= (1 << u1) | (1 << u2)
                improved = True
                break
    return sorted(S)

S2 = local_improve(bestS)
print("after local improve:", len(S2))
print("independent check:", is_independent(S2))

# save best set
with open("best_is.txt", "w") as f:
    for i in S2:
        x, w = verts[i]
        f.write("%d %d\n" % (x, w))
print("saved best_is.txt, size", len(S2))
