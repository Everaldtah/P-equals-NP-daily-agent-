E=[(0, 15), (0, 21), (0, 23), (1, 16), (1, 22), (2, 13), (2, 17), (2, 23), (3, 13), (3, 14), (3, 18), (4, 14), (4, 15), (4, 19), (5, 13), (5, 15), (5, 16), (5, 20), (6, 14), (6, 16), (6, 17), (6, 21), (7, 15), (7, 17), (7, 18), (7, 22), (8, 16), (8, 18), (8, 19), (8, 23), (9, 17), (9, 19), (9, 20), (10, 18), (10, 20), (10, 21), (11, 13), (11, 19), (11, 21), (11, 22), (12, 14), (12, 20), (12, 22), (12, 23)]
from collections import defaultdict
N=defaultdict(set)
for u,v in E: N[u].add(v); N[v].add(u)
for v in sorted(N): print(v,len(N[v]),sorted(N[v]))
from itertools import combinations
c4=[(a,b) for a,b in combinations(range(24),2) if len(N[a]&N[b])>=2]
print("C4 pairs",c4)
