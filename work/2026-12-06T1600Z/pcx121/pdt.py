# bounded search: parity decision tree (queries = sums of <= MAXS variables) for PHP(4,3), min leaves (memo on point sets)
import sys, itertools
from functools import lru_cache
sys.setrecursionlimit(100000)
P,H=4,3; n=P*H; var=lambda i,k:i*H+k
MAXS=int(sys.argv[1])
axioms=[[(var(i,k),1) for k in range(H)] for i in range(P)]+[[(var(i,k),0),(var(j,k),0)] for k in range(H) for i in range(P) for j in range(i+1,P)]
pts=range(1<<n)
def mask(pred):
    m=0
    for a in pts:
        if pred(a): m|=1<<a
    return m
fals=[mask(lambda a,ax=ax: all(((a>>v)&1)!=b for v,b in ax)) for ax in axioms]
forms=[c for s in range(1,MAXS+1) for c in itertools.combinations(range(n),s)]
fm=[mask(lambda a,c=c: sum((a>>v)&1 for v in c)%2==1) for c in forms]
FULL=(1<<(1<<n))-1
@lru_cache(None)
def best(S,budget):
    # min leaves for point set S, or budget+1 if > budget
    if any(S & ~f ==0 for f in fals): return 1
    if budget<2: return budget+1
    r=budget+1
    for f in fm:
        A=S&f; B=S&~f
        if A==0 or B==0: continue
        a=best(A,r-2)
        if a>=r-1: continue
        b=best(B,r-1-a)
        if a+b<r: r=a+b
    return r
for bud in range(4,40):
    best.cache_clear()
    v=best(FULL,bud)
    print('budget',bud,'->',v if v<=bud else '>budget',flush=True)
    if v<=bud: break
