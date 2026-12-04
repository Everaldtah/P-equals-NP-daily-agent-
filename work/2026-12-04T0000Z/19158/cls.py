# cls.py n: canonical classes of n x n tables under row/col permutation and transpose -> clsN.pkl
import sys, itertools, pickle
n = int(sys.argv[1]); P = list(itertools.permutations(range(n)))
seen = set(); cls = []
for T in range(1 << (n * n)):
    if T in seen: continue
    rows = [[(T >> (n * i + j)) & 1 for j in range(n)] for i in range(n)]
    orb = set()
    for M in (rows, [list(r) for r in zip(*rows)]):
        for rp in P:
            for cp in P:
                orb.add(sum(M[rp[i]][cp[j]] << (n * i + j) for i in range(n) for j in range(n)))
    seen |= orb; cls.append(min(orb))
pickle.dump(cls, open('cls%d.pkl' % n, 'wb')); print(len(cls))
