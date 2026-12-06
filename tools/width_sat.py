# L-lib-28442: width-4 resolution saturation for Cls(Ring k m) s t; prints derivation if empty clause found
import sys, time, pickle
k,m,w=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]); s,t=(int(sys.argv[5]),int(sys.argv[6])) if len(sys.argv)>6 else (0,1)
N=[]
for v in range(k*m):
    l=[(v//m)*m+(v%m+1)%m]
    if (v%m)%2==0 and v//m+1<k: l.append(v+m)
    if (v%m)%2==1 and 1<=v//m: l.append(v-m)
    N.append(l)
def lit(x,b): return (x+1) if b else -(x+1)
F=[frozenset([lit(s,True)]),frozenset([lit(t,False)])]
for v in range(k*m): F.append(frozenset([lit(v,False)]+[lit(y,True) for y in N[v]]))
for v in range(k*m): F.append(frozenset([lit(v,True)]+[lit(y,False) for y in N[v]]))
F=list(dict.fromkeys(F))
cls={}; order=[]; parent={}
from collections import defaultdict
occ=defaultdict(set)
def add(c,par):
    if c in cls: return False
    # subsumption check (forward): skip if some existing clause subsumes c
    for l in c:
        for d in occ[l]:
            if len(d)<=len(c) and d<=c: return False
    cls[c]=len(order); order.append(c); parent[c]=par
    for l in c: occ[l].add(c)
    return True
for c in F: add(c,None)
q=list(order); qi=0; t0=time.time()
while qi<len(q):
    c=q[qi]; qi+=1
    if c not in cls: continue
    for l in c:
        for d in list(occ[-l]):
            r=(c-{l})|(d-{-l})
            if len(r)>w: continue
            if any(-x in r for x in r): continue
            r=frozenset(r)
            if add(r,(c,d,abs(l))):
                q.append(r)
                if len(r)==0:
                    print('EMPTY after',len(order),'clauses',time.time()-t0,'s',flush=True)
                    pickle.dump((F,parent,order),open(sys.argv[4],'wb'))
                    sys.exit(0)
    if qi%20000==0: print(qi,len(order),round(time.time()-t0),flush=True)
print('SATURATED without empty clause:',len(order),'clauses',flush=True)
