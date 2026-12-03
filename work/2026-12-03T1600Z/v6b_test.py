import sys, time
sys.path.insert(0, '/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/tools/v6b')
from mirror import *
d = parse_file(sys.argv[1])
P = d['P']; E = Eng(P)
print('P', P, 'T', d['T'], 'K', d['K'], 'nroots', len(d['roots']), 'nplans', len(d['plans']))
# check rows2P / INP2P / goal
def oneEach(u, v): return [i == u for i in range(6)] + [j == v for j in range(6)]
X = [oneEach(*p) for p in d['rows2P']]
beh = [sum((1 << r) for r, w in enumerate(X) if w[i]) for i in range(12)]
print('INP match', beh == d['INP'] or [b in d['INP'] for b in beh])
goal = sum((1 << r) for r, p in enumerate(d['rows2P']) if (d['T'] >> (6 * p[0] + p[1])) & 1)
print('goal == M60', goal == E.M60)
INP = d['INP']; K = d['K']
roots = [list(c) for m in range(len(INP) + 1) for c in itertools.combinations(INP, m) if okRoot(E, list(c), K)]
print('roots', len(roots), sorted(map(tuple, roots)) == sorted(map(tuple, d['roots'])))
tot = 0
for l in d['roots']:
    key = sum(1 << i for i, x in enumerate(INP) if x in l)
    pl = [v for v in d['plans'] if v[0] == key]
    r1, p, q = pl[0][1:] if pl else (0, 0, P)
    keep = E.M2 ^ maskOf(r1, INP)
    E.nodes = 0; E.memo = {}
    t = time.time(); ok = E.checkPlan(l, keep, p, q, K)
    tot += E.nodes
    print(key, r1, p, q, ok, E.nodes, round(time.time() - t, 2), flush=True)
print('total nodes', tot)
