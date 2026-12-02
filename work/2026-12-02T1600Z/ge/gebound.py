# gate-elimination lower bound: B(f) = max_i max(1+B(f|x_i=c) [f|c nonconst], 2+min(B(f|0),B(f|1)) [both nonconst]); exact at n<=LEAF
import sys, functools
sys.path.insert(0, __file__.rsplit('/',1)[0])
from exact import exact
LEAF=int(sys.argv[3]) if len(sys.argv)>3 else 3
def restrict(n,T,i,c):
    R=0; j=0
    for k in range(1<<(n-1)):
        lo=k & ((1<<i)-1); hi=k>>i
        idx=lo | (c<<i) | (hi<<(i+1))
        if (T>>idx)&1: R|=1<<k
    return R
def const(n,T): return T==0 or T==(1<<(1<<n))-1
@functools.lru_cache(None)
def B(n,T):
    if n<=LEAF: return exact(n,T),('leaf',)
    best=(-1,None)
    for i in range(n):
        T0=restrict(n,T,i,0); T1=restrict(n,T,i,1)
        if T0==T1: continue
        bs={}
        for c,Tc in ((0,T0),(1,T1)):
            if not const(n-1,Tc): bs[c]=B(n-1,Tc)[0]
        for c in bs:
            if 1+bs[c]>best[0]: best=(1+bs[c],('one',i,c))
        if len(bs)==2 and 2+min(bs.values())>best[0]: best=(2+min(bs.values()),('two',i))
    return best
if __name__=='__main__':
    n=int(sys.argv[1]); T=int(sys.argv[2],0)
    print(B(n,T))
