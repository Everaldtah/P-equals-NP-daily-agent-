# plans.py T K : for 6x6 table T (bit 6*i+j), all (true,false) point pairs, find a plan
# (r1 = inputs to kill, p, q) for every root at level K (K = value-1). Prints JSON with pairs, roots, plans.
# env NT=1 (default): NOT gates allowed in the lower bound (the engine of merged V_meta_124972__k13).
import sys, json, itertools, time, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mirror import *
T = int(sys.argv[1]); K = int(sys.argv[2])
NT = os.environ.get('NT', '1') == '1'
pts = [(i, j) for i in range(6) for j in range(6)]
tru = [p for p in pts if (T >> (6 * p[0] + p[1])) & 1]; fal = [p for p in pts if not (T >> (6 * p[0] + p[1])) & 1]
pairs = [(t, f) for t in tru for f in fal]
P = len(pairs)
rows2P = [t for t, f in pairs] + [f for t, f in pairs]
E = Eng(P, NT)
def oneEach(u, v): return [i == u for i in range(6)] + [j == v for j in range(6)]
X = [oneEach(*p) for p in rows2P]
beh = [sum((1 << r) for r, w in enumerate(X) if w[i]) for i in range(12)]
INP = [b for b in beh if b != 0 and b != E.M2]
assert len(set(INP)) == len(INP)
roots = [list(c) for m in range(1, len(INP) + 1) for c in itertools.combinations(INP, m) if okRoot(E, list(c), K)]
print('P', P, 'roots', len(roots), file=sys.stderr)
masks = sorted(range(1, 1 << len(INP)), key=lambda s: -bin(s).count('1'))
def kept_pq(keep):
    p = next((i for i in range(P) if (keep >> i) & 1), None)
    q = next((i for i in range(P, 2 * P) if (keep >> i) & 1), None)
    return p, q
plans = []; total = 0; t0 = time.time()
cache = {}
for l in roots:
    key = sum(1 << i for i, x in enumerate(INP) if x in l)
    found = None
    for s in masks:
        if s not in cache:
            keep = E.M2 ^ maskOf(s, INP); p, q = kept_pq(keep)
            cache[s] = None if p is None or q is None else (keep, p, q)
        if cache[s] is None: continue
        keep, p, q = cache[s]
        E.nodes = 0; E.memo = {}
        if E.checkPlan(l, keep, p, q, K):
            found = (key, s, p, q, E.nodes); break
    if found is None:
        print('FAIL root', key, file=sys.stderr); plans.append((key, None)); continue
    total += found[4]
    plans.append(found)
    print('root', found, round(time.time() - t0, 1), file=sys.stderr, flush=True)
json.dump(dict(T=T, K=K, P=P, NT=NT, pairs=[[list(t), list(f)] for t, f in pairs], INP=[str(x) for x in INP],
               beh=[str(x) for x in beh], roots=[[INP.index(x) for x in l] for l in roots], plans=plans, nodes=total), sys.stdout)
print('total nodes', total, 'fails', sum(1 for p in plans if p[1] is None), file=sys.stderr)
