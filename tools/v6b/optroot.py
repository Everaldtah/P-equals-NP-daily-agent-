# optroot.py PLANS.json ROOTKEY : try every kill mask (and p,q among the first kept coords) for one root,
# keep the cheapest passing plan. Prints "best key s p q nodes".
import sys, json, os, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mirror import *
d = json.load(open(sys.argv[1])); key = int(sys.argv[2]); K = d['K']; P = d['P']
E = Eng(P, d.get('NT', True)); INP = [int(x) for x in d['INP']]
l = [INP[i] for i in range(len(INP)) if (key >> i) & 1]
cur = [p for p in d['plans'] if p[0] == key][0]
best = (cur[4], cur[1], cur[2], cur[3]) if cur[1] is not None else (10**9, None, None, None)
NPQ = int(os.environ.get('NPQ', '3'))
for s in range(1, 1 << len(INP)):
    keep = E.M2 ^ maskOf(s, INP)
    ps = [i for i in range(P) if (keep >> i) & 1][:NPQ]; qs = [i for i in range(P, 2 * P) if (keep >> i) & 1][:NPQ]
    for p in ps:
        for q in qs:
            E.nodes = 0; E.memo = {}; E.cap = best[0]
            try: ok = E.checkPlan(l, keep, p, q, K)
            except OverflowError: continue
            if ok and E.nodes < best[0]:
                best = (E.nodes, s, p, q); print('better', best, flush=True)
print('best', key, best[1], best[2], best[3], best[0])
