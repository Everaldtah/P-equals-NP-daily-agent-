# exact fan-in-2 AND/OR/NOT circuit size (every gate counted) of an n-input table T (bit k = f(x), k=sum x_i 2^i)
import sys
from pysat.solvers import Solver
def sat_size(n,T,S,solver='cadical153'):
    P=1<<n; cnt=[0]
    def nv(): cnt[0]+=1; return cnt[0]
    cl=[]; val={}
    for g in range(S):
        for k in range(P): val[n+g,k]=nv()
    def V(w,k): return bool((k>>w)&1) if w<n else val[w,k]
    for g in range(S):
        w=n+g; choices=[]
        for a in range(w):
            for b in range(a+1,w):
                choices+= [('and',a,b),('or',a,b)]
            choices.append(('not',a,a))
        lits=[]
        for ch in choices:
            s=nv(); lits.append((s,ch))
        cl.append([s for s,_ in lits])
        for s,(op,a,b) in lits:
            for k in range(P):
                o=val[w,k]; va=V(a,k); vb=V(b,k)
                for x in (0,1):
                    if isinstance(va,bool) and va!=bool(x): continue
                    for y in (0,1):
                        if isinstance(vb,bool) and vb!=bool(y): continue
                        if op=='not' and x!=y: continue
                        r=(x&y) if op=='and' else (x|y) if op=='or' else 1-x
                        c=[-s]
                        if not isinstance(va,bool): c.append(-va if x else va)
                        if op!='not' and not isinstance(vb,bool): c.append(-vb if y else vb)
                        c.append(o if r else -o); cl.append(c)
    # output = last gate
    w=n+S-1
    for k in range(P): cl.append([val[w,k]] if (T>>k)&1 else [-val[w,k]])
    with Solver(name=solver,bootstrap_with=cl) as sv: return sv.solve()
memo={}
def exact(n,T):
    P=1<<n; full=(1<<P)-1
    if T==0 or T==full: return 0
    for i in range(n):
        m=sum(1<<k for k in range(P) if (k>>i)&1)
        if T==m: return 0
    key=(n,T)
    if key in memo: return memo[key]
    S=1
    while not sat_size(n,T,S): S+=1
    memo[key]=S; return S
if __name__=='__main__':
    print(exact(int(sys.argv[1]),int(sys.argv[2],0)))
