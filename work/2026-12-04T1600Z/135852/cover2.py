# enumerate covers of the ones by <= 3 nodes (cover.py node kinds), compute OR-term cost with sharing of pairwise common
# subterms (greedy, one shared subterm per pair of terms), print those with estimated gates <= LIMIT
import sys, itertools
exec(open(sys.argv[0].replace('cover2.py', 'cover.py')).read().split('# keep only')[0])
LIMIT = int(sys.argv[2])
full = (1 << len(cells)) - 1
items = sorted(best.items(), key=lambda x: x[1][0])
def terms(desc):
    if desc[0] == 'and':
        _, R1, C1, R2, C2 = desc
        return [frozenset(['r%d' % i for i in R1] + ['c%d' % j for j in C1]), frozenset(['r%d' % i for i in R2] + ['c%d' % j for j in C2])], 1
    _, R, C = desc
    return [frozenset(['r%d' % i for i in R] + ['c%d' % j for j in C])], 1
def est(descs):
    ts = []; extra = 0
    for d in descs: t, e = terms(d); ts += t; extra += e
    ts = list(set(ts))
    base = sum(len(t) - 1 for t in ts)
    # greedy sharing: repeatedly take the largest common subset (size>=2) of two terms, compute it once
    saved = 0
    used = [set(t) for t in ts]
    while True:
        bestc = None
        for a, b in itertools.combinations(range(len(used)), 2):
            c = used[a] & used[b]
            if len(c) >= 2 and (bestc is None or len(c) > len(bestc[0])): bestc = (c, a, b)
        if not bestc: break
        c, a, b = bestc; saved += len(c) - 1
        tok = 'S%d' % saved
        used[a] = (used[a] - c) | {tok}; used[b] = (used[b] - c) | {tok}
    return base - saved + extra + len(descs) - 1
res = []
for (m1, (c1, d1)), (m2, (c2, d2)) in itertools.combinations(items, 2):
    if m1 | m2 == full and c1 + c2 + 1 <= LIMIT + 6:
        e = est([d1, d2])
        if e <= LIMIT: res.append((e, d1, d2))
print('two-node', len(res))
for r in sorted(res)[:20]: print(r)
