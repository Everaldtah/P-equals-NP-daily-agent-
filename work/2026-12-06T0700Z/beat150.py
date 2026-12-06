#!/usr/bin/env python3
"""L-clb-709: try to beat the 150 split construction.
- Is the 150-set maximal? Try (1,2) and (2,3) swaps from it.
- Simulated annealing / iterated local search from perturbed 150-sets.
- Greedy max-clique in G (for the averaging bound alpha <= 11550/omega).
"""
import itertools, random, sys, time

N = 11
ELEMS = list(range(N))

def subsets(k):
    return [sum(1 << i for i in c) for c in itertools.combinations(ELEMS, k)]

FOUR = subsets(4)
FOUR_IDX = {s: i for i, s in enumerate(FOUR)}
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
    Xbit[FOUR_IDX[x]] |= (1 << i)
    Wbit[FOUR_IDX[w]] |= (1 << i)
meet1 = []
for u in FOUR:
    meet1.append([v for v in FOUR if bin(u & v).count("1") == 1])
adj = [0] * n
for i, (x, w) in enumerate(verts):
    a = 0
    for v in meet1[FOUR_IDX[w]]:
        a |= Xbit[FOUR_IDX[v]]
    for v in meet1[FOUR_IDX[x]]:
        a |= Wbit[FOUR_IDX[v]]
    adj[i] = a
print("graph built, n =", n, flush=True)

def bits(mask):
    while mask:
        lsb = mask & -mask
        yield lsb.bit_length() - 1
        mask ^= lsb

def is_independent(S):
    sel = 0
    for i in S:
        if adj[i] & sel:
            return False
        sel |= (1 << i)
    return True

# 150 split construction
A = sum(1 << i for i in range(5))
B = sum(1 << i for i in range(5, 11))
S150 = []
for (x, w) in verts:
    if x & w:
        continue
    if (x & ~A) == 0 and (w & ~B) == 0:
        S150.append(pos[(x, w)])
    elif (x & ~B) == 0 and (w & ~A) == 0:
        S150.append(pos[(x, w)])
assert len(S150) == 150 and is_independent(S150)
print("S150 ok", flush=True)

def selmask(S):
    m = 0
    for i in S:
        m |= (1 << i)
    return m

def free_vertices(sel):
    """vertices with no neighbour in sel (and not in sel)."""
    # blocked = sel | union of adj[i] for i in sel
    blocked = sel
    m = sel
    while m:
        lsb = m & -m
        blocked |= adj[lsb.bit_length() - 1]
        m ^= lsb
    return (~blocked) & ((1 << n) - 1)

t0 = time.time()
# 1) maximality: any single addable vertex?
sel = selmask(S150)
free = free_vertices(sel)
print("addable vertices to S150:", bin(free).count("1"), flush=True)

# 2) (1,2)-swaps from S150: remove v, then find 2 non-adjacent addable vertices
def two_addable_after_removal(S, v):
    sel2 = selmask(S) & ~(1 << v)
    free2 = free_vertices(sel2)
    # candidates must be adjacent to v (else they'd have been addable before)
    cands = [i for i in bits(free2) if (adj[i] >> v) & 1]
    # find a non-adjacent pair among cands
    for a_i in range(len(cands)):
        for b_i in range(a_i + 1, len(cands)):
            u1, u2 = cands[a_i], cands[b_i]
            if not (adj[u1] >> u2) & 1:
                return (u1, u2)
    return None

found12 = []
for v in S150:
    r = two_addable_after_removal(S150, v)
    if r:
        found12.append((v, r))
print("(1,2)-swaps from S150:", len(found12), found12[:5], flush=True)

# 3) iterated local search: perturb S150 (remove k random), greedy refill + local improve
def greedy_refill(S, rng):
    sel = selmask(S)
    order = [i for i in range(n) if not (sel >> i) & 1]
    rng.shuffle(order)
    S = set(S)
    for i in order:
        if not (adj[i] & sel):
            S.add(i)
            sel |= (1 << i)
    return sorted(S)

def local_improve(S):
    """repeatedly: add any free vertex; (1,2)-swap while possible."""
    S = set(S)
    sel = selmask(S)
    changed = True
    while changed:
        changed = False
        free = free_vertices(sel)
        for i in bits(free):
            S.add(i); sel |= (1 << i); changed = True
        if changed:
            continue
        # (1,2) swap: for each v in S, look for 2 addable after removing v
        for v in list(S):
            sel2 = sel & ~(1 << v)
            free2 = free_vertices(sel2)
            cands = [i for i in bits(free2) if (adj[i] >> v) & 1]
            done = False
            for a_i in range(len(cands)):
                for b_i in range(a_i + 1, len(cands)):
                    u1, u2 = cands[a_i], cands[b_i]
                    if not (adj[u1] >> u2) & 1:
                        S.discard(v); sel &= ~(1 << v)
                        S.add(u1); S.add(u2); sel |= (1 << u1) | (1 << u2)
                        changed = True; done = True
                        break
                if done:
                    break
            if done:
                break
    return sorted(S)

rng = random.Random(999)
best = S150
bestsize = 150
for it in range(60):
    k = rng.choice([1, 2, 3, 5, 8, 12, 20])
    S = set(best)
    for v in rng.sample(sorted(S), k):
        S.discard(v)
    S = greedy_refill(sorted(S), rng)
    S = local_improve(S)
    if len(S) > bestsize:
        bestsize = len(S)
        best = S
        print("ILS iter", it, "k", k, "-> new best", bestsize, flush=True)
        if bestsize >= 151:
            break
print("ILS best:", bestsize, "time %.0fs" % (time.time() - t0), flush=True)
with open("best_is2.txt", "w") as f:
    for i in best:
        x, w = verts[i]
        f.write("%d %d\n" % (x, w))

# 4) greedy max clique in G (independent set in complement)
def greedy_clique(order):
    C = []
    cand = (1 << n) - 1
    for i in order:
        if (cand >> i) & 1:
            C.append(i)
            cand &= adj[i]
            cand &= ~(1 << i)
    return C

bestC = greedy_clique(list(range(n)))
print("greedy clique:", len(bestC), flush=True)
rng2 = random.Random(7)
for trial in range(100):
    order = list(range(n))
    rng2.shuffle(order)
    C = greedy_clique(order)
    if len(C) > len(bestC):
        bestC = C
        print("clique trial", trial, "->", len(C), flush=True)
print("best clique:", len(bestC), "=> averaging bound alpha <=",
      11550 // len(bestC) if 11550 % len(bestC) == 0 else 11550 / len(bestC), flush=True)
