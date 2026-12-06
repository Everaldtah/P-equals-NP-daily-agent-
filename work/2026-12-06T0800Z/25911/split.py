import random, json, sys
exec(open('fold.py').read().split('print(')[0])
F0 = [[(l // 2, l % 2) for l in c] for c in Cl]
def attempt(seed):
    random.seed(seed); F = [list(c) for c in F0]; nv = 27; orig = {v: v for v in range(27)}
    occ = [(i, p) for i in range(len(F)) for p in range(3)]
    for rnd in range(3):
        random.shuffle(occ)
        for (i, p) in occ:
            if nv == 37: return F, orig
            v, s = F[i][p]
            if sum(1 for c in F for x, _ in c if x == v) < 2: continue
            G = [list(c) for c in F]; G[i][p] = (nv, s)
            if not sat(G): F = G; orig[nv] = orig[v]; nv += 1
    return None, nv
for seed in range(200):
    F, o = attempt(seed)
    if F: print('found seed', seed); json.dump({'F': F, 'orig': o}, open('cut.json', 'w')); break
    else: print('seed', seed, 'reached', o, flush=True)
