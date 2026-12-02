# v6value.py T K1 : run the mirrored kernel search at level K1 over all roots; print a live chain if one exists
import sys,time
from v6search import S
T=int(sys.argv[1]); K1=int(sys.argv[2])
s=S(T)
def find(n,ws):
    s.cnt+=1
    if ws==[s.M60]: return [ws]
    if n==0: return None
    if n==1:
        return [ws,[s.M60]] if s.reach1(ws) else None
    for c in s.kidsL(n-1,ws):
        p=find(n-1,c)
        if p: return [ws]+p
    return None
R=s.roots(K1); print('roots',len(R),flush=True)
tot=0
for i,l in enumerate(R):
    t=time.time(); s.cnt=0; p=find(K1,l); tot+=s.cnt
    print(i,len(l),p is not None,s.cnt,'%.1fs'%(time.time()-t),flush=True)
    if p:
        print('CHAIN',[[s.INP.index(x) if x in s.INP else hex(x) for x in st] for st in p]); 
        import pickle; pickle.dump(p,open('chain_%d_%d.pkl'%(T,K1),'wb')); break
print('total nodes',tot)
