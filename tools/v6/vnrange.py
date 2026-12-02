# vnrange.py T K1 start step : run the mirrored search on roots start, start+step, ...; NN env = side, NT env = 1/0
import sys,time,pickle,os
from vnsearch import S
T,K1,st,sp=map(int,sys.argv[1:5]); s=S(T,os.environ.get("NT","1")=="1")
def find(n,ws):
    s.cnt+=1
    if ws==[s.M60]: return [ws]
    if n==0: return None
    if n==1: return [ws,[s.M60]] if s.reach1(ws) else None
    for c in s.kidsL(n-1,ws):
        p=find(n-1,c)
        if p: return [ws]+p
    return None
R=s.roots(K1)
for i in range(st,len(R),sp):
    t=time.time(); s.cnt=0; p=find(K1,R[i])
    print(i,len(R[i]),p is not None,s.cnt,'%.1fs'%(time.time()-t),flush=True)
    if p:
        pickle.dump(p,open('chain_%d_%d_%d.pkl'%(T,K1,i),'wb')); print('FOUND'); break
