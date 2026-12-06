import itertools, json
exec(open('fold.py').read().split('print(')[0])
F0 = [[(l // 2, l % 2) for l in c] for c in Cl]
good = []
for v in range(27):
    occ = [(i, p) for i in range(37) for p in range(3) if F0[i][p][0] == v]
    d = len(occ); cnt = 0
    for mask in range(1, 2 ** (d - 1)):
        A = [occ[k] for k in range(d) if mask >> k & 1]
        G = [list(c) for c in F0]
        for (i, p) in A: G[i][p] = (27, G[i][p][1])
        if not sat(G): good.append((v, A)); cnt += 1
    print(v, 'deg', d, 'unsat bipartitions', cnt, flush=True)
json.dump(good, open('good2.json', 'w'))
