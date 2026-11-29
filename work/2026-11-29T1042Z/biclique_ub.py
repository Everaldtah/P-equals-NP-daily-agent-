# Upper bound for monotone fan-in-2 circuit of OR of edges via biclique cover:
# biclique (A,B): (|A|-1)+(|B|-1)+1 gates; k bicliques joined with k-1 ORs. No sharing counted.
import itertools,sys
E=[tuple(map(int,e.split('-'))) for e in sys.argv[1].split(',')]
n=8; adj=set(E)|{(b,a) for a,b in E}
bic=[]
for A in range(1,1<<n):
    for B in range(A+1,1<<n):
        if A&B: continue
        a=[i for i in range(n) if A>>i&1]; b=[i for i in range(n) if B>>i&1]
        if all((i,j) in adj for i in a for j in b):
            cov=frozenset(tuple(sorted((i,j))) for i in a for j in b)
            bic.append((len(a)+len(b)-1,cov,a,b))
allE=frozenset(tuple(sorted(e)) for e in E)
best=[99,None]
bic.sort(key=lambda t:-len(t[1]))
# keep only maximal-ish candidates with ratio
from functools import lru_cache
def dfs(rem,cost,ch):
    if cost-1>=best[0]: return
    if not rem:
        best[0]=cost-1; best[1]=list(ch); print(best[0],[(c[2],c[3]) for c in ch],flush=True); return
    e=min(rem)
    for c in bic:
        if e in c[1]:
            ch.append(c); dfs(rem-c[1],cost+c[0]+1,ch); ch.pop()
dfs(allE,0,[])
