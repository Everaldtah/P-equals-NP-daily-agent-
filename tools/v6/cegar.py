# cegar.py T K1 : find a small set of (true,false) pairs on which the mirrored search at level K1 still refutes
import sys,os,random,time
from vnsearch import S
from vngen import pairs_for
NN=int(os.environ.get('NN','6'))
T,K1=int(sys.argv[1]),int(sys.argv[2]); random.seed(int(os.environ.get('SEED','1')))
allp=pairs_for(T)
def circ(s,p,pairs):
    rows=[a for a,b in pairs]+[b for a,b in pairs]
    enc=lambda bits: sum(b<<i for i,b in enumerate(bits))
    wire={}
    for i in range(2*NN):
        x=enc([int(r[0]==i) if i<NN else int(r[1]==i-NN) for r in rows]); wire.setdefault(x,('in',i))
    wire.setdefault(0,('c0',)); wire.setdefault(s.M2,('c1',))
    G=[]
    def val(w,u,v):
        if w[0]=='in': i=w[1]; return int(i==u) if i<NN else int(i-NN==v)
        if w[0]=='c0': return 0
        if w[0]=='c1': return 1
        op,a,b=w
        if op=='not': return 1-val(a,u,v)
        x,y=val(a,u,v),val(b,u,v); return x&y if op=='and' else x|y
    for st,t in zip(p,p[1:]):
        new=[z for z in t if z not in st]
        if not new: continue
        z=new[0]
        if z in wire: continue
        cand=None
        for a in st:
            if s.M2^a==z: cand=('not',wire[a],None); break
            for b in st:
                if a!=b and (a&b)==z: cand=('and',wire[a],wire[b]); break
                if a!=b and (a|b)==z: cand=('or',wire[a],wire[b]); break
            if cand: break
        if cand is None and len(st)<=2 and z==s.M60:
            a=st[0]
            if len(st)==1: cand=('not',wire[a],None)
            else:
                b=st[1]; cand=('and' if a&b==z else 'or',wire[a],wire[b])
        assert cand,(st,t)
        wire[z]=cand
    return lambda u,v: val(wire[s.M60],u,v)
pairs=random.sample(allp,int(os.environ.get('INIT','6')))
it=0
while True:
    it+=1; s=S(T,True,pairs); R=s.roots(K1); tot=0; found=None
    def find(n,ws):
        s.cnt+=1
        if ws==[s.M60]: return [ws]
        if n==0: return None
        if n==1: return [ws,[s.M60]] if s.reach1(ws) else None
        for c in s.kidsL(n-1,ws):
            q=find(n-1,c)
            if q: return [ws]+q
        return None
    t0=time.time()
    for l in R:
        s.cnt=0; q=find(K1,l); tot+=s.cnt
        if q: found=q; break
    if not found:
        print('REFUTED P=%d roots=%d nodes=%d it=%d'%(len(pairs),len(R),tot,it)); print('PAIRS',pairs); break
    f=circ(s,found,pairs)
    bad=[(a,b) for a,b in allp if not (f(*a)==1 and f(*b)==0)]
    assert bad, 'real circuit found!'
    add=random.sample(bad,min(len(bad),int(os.environ.get('ADD','2'))))
    pairs=pairs+add
    print('it',it,'P',len(pairs),'nodes',tot,'bad',len(bad),'%.1fs'%(time.time()-t0),flush=True)
