# minimum number of leaves of an ordinary decision tree for the PHP(4,3) falsified-clause search problem
import sys
from functools import lru_cache
sys.setrecursionlimit(100000)
P,H=4,3
var=lambda i,k:i*H+k
axioms=[[(var(i,k),1) for k in range(H)] for i in range(P)]+[[(var(i,k),0),(var(j,k),0)] for k in range(H) for i in range(P) for j in range(i+1,P)]
def falsified(st):
    for a in axioms:
        if all(st[v]!=2 and st[v]!=b for v,b in a): return True
    return False
@lru_cache(None)
def best(st):
    if falsified(st): return 1
    r=10**9
    for v in range(P*H):
        if st[v]==2:
            s0=st[:v]+(0,)+st[v+1:]; s1=st[:v]+(1,)+st[v+1:]
            r=min(r,best(s0)+best(s1))
    return r
print('min leaves',best((2,)*(P*H)))
