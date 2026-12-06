import sys, time
from check import disjoint, N
n=18
# order vertices: BFS from 3 and 5
order=[]; fr=[3,5]
while fr:
    v=fr.pop(0)
    if v in order: continue
    order.append(v); fr+=N[v]
order+=[v for v in range(n) if v not in order]
print('order',order)
M=[l[:] for l in N]
nodes=[0]; cex=[]; t0=time.time()
def rec(i):
    nodes[0]+=1
    if disjoint(M,3,5): return
    if i==n:
        cex.append([l[:] for l in M]); print('CEX',M,flush=True); return
    v=order[i]
    for x in range(n):
        if x==v or x in M[v]: continue
        M[v].append(x); rec(i+1); M[v].pop()
        if len(cex)>0: return
rec(0)
print('nodes',nodes[0],'cex',len(cex),round(time.time()-t0,1),'s')
