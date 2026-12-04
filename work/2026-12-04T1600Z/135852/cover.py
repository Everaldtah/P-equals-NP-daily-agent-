# Min-cost cover of the ones of a 6x6 table by "mixed AND" nodes AND(R1|C1, R2|C2) (cells R1xC2 + R2xC1, R1,R2 and
# C1,C2 disjoint; cost |R1|+|C1|+|R2|+|C2|-1) and NOT nodes NOT(R|C) (cells notR x notC, cost |R|+|C|), joined by ORs
# (nodes-1). No sharing between nodes (an upper bound on the circuit size of this shape).
import sys, itertools
T = int(sys.argv[1])
one = {(i, j) for i in range(6) for j in range(6) if (T >> (6 * i + j)) & 1}
cells = sorted(one); idx = {c: k for k, c in enumerate(cells)}
def mask(cs): return sum(1 << idx[c] for c in cs)
best = {}
def add(cs, cost, desc):
    if not cs or not cs <= one: return
    m = mask(cs)
    if m not in best or best[m][0] > cost: best[m] = (cost, desc)
subsets = [frozenset(s) for r in range(7) for s in itertools.combinations(range(6), r)]
for R1 in subsets:
    for C2 in subsets:
        if not R1 and not C2: continue
        A = {(i, j) for i in R1 for j in C2}
        if not A <= one: continue
        for R2 in subsets:
            if R1 & R2: continue
            for C1 in subsets:
                if C1 & C2: continue
                if not (R1 or C1) or not (R2 or C2): continue
                B = {(i, j) for i in R2 for j in C1}
                if not B <= one: continue
                add(A | B, len(R1) + len(C1) + len(R2) + len(C2) - 1, ('and', tuple(R1), tuple(C1), tuple(R2), tuple(C2)))
for R in subsets:
    for C in subsets:
        if not R and not C: continue
        add({(i, j) for i in range(6) for j in range(6) if i not in R and j not in C}, len(R) + len(C), ('not', tuple(R), tuple(C)))
# keep only maximal-ish: dp over cover
full = (1 << len(cells)) - 1
items = sorted(best.items(), key=lambda x: x[1][0])
print('nodes', len(items))
import heapq
dist = {0: 0}; prev = {}
pq = [(0, 0)]
while pq:
    d, m = heapq.heappop(pq)
    if d > dist.get(m, 99): continue
    if m == full: break
    low = (~m) & full; low = low & -low
    for nm, (c, desc) in items:
        if not nm & low: continue
        m2 = m | nm; d2 = d + c + 1
        if d2 < dist.get(m2, 99): dist[m2] = d2; prev[m2] = (m, desc); heapq.heappush(pq, (d2, m2))
print('min cost', dist[full] - 1)
m = full
while m: m, desc = prev[m]; print(desc)
