#!/usr/bin/env python3
"""L-clb-709: exact test — is there an independent set of size >= 151 inside
the union of THREE split families? Encode as SAT (z3) with a cardinality
constraint. If SAT, L-clb-709 is false. If UNSAT for the triples tested, more
evidence that alpha = 150.
"""
import itertools
import z3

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

def test_union(split_As, label):
    U = []
    seen = set()
    for A in split_As:
        for v in split_family(A):
            if v not in seen:
                seen.add(v)
                U.append(v)
    Uset = set(U)
    # edges inside U
    s = z3.Solver()
    s.set("timeout", 300000)
    xs = {v: z3.Bool("x%d" % v) for v in U}
    for i, u in enumerate(U):
        nb = adj[u]
        for w in bits(nb):
            if w in Uset and w > u:
                s.add(z3.Not(z3.And(xs[u], xs[w])))
    s.add(z3.PbGe([(xs[v], 1) for v in U], 151))
    print("%s: |U| = %d, solving..." % (label, len(U)), flush=True)
    r = s.check()
    print("%s: %s" % (label, r), flush=True)
    if r == z3.sat:
        mdl = s.model()
        chosen = [v for v in U if z3.is_true(mdl[xs[v]])]
        print("%s: FOUND independent set of size %d" % (label, len(chosen)),
              flush=True)
        with open("found151.txt", "w") as f:
            for v in chosen:
                xx, ww = verts[v]
                f.write("%d %d\n" % (xx, ww))
        return chosen
    return None

A0 = sum(1 << i for i in range(5))                       # {0,1,2,3,4}
A_close1 = sum(1 << i for i in [0, 1, 2, 3, 5])         # swap 4 -> 5
A_close2 = sum(1 << i for i in [0, 1, 2, 3, 6])         # swap 4 -> 6
A_far1 = sum(1 << i for i in [5, 6, 7, 8, 9])           # disjoint-ish
A_far2 = sum(1 << i for i in [5, 6, 7, 8, 10])
A_mid1 = sum(1 << i for i in [0, 1, 5, 6, 7])

test_union([A0, A_close1, A_close2], "three close splits")
test_union([A0, A_far1, A_far2], "three far splits")
test_union([A0, A_close1, A_far1], "mixed splits")
test_union([A0, A_close1, A_close2, A_far1], "four splits (close+far)")
print("done", flush=True)
