# Python mirror of the kernel search in the V_meta 6x6 value files (nopt / kidsL / ROOTS), for planning and exact search.
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from vngen import consts
sys.setrecursionlimit(100000)
class S:
    def __init__(s,T,NT=True,pairs=None):
        s.P,rows,bn=consts(T,pairs); P=s.P
        s.M60,s.P60,s.M2,s.NGOAL=bn[:4]; s.INP=bn[4:]; s.NT=NT
        s.cnt=0
    def nsep(s,d,x):
        lo=x&s.M60; hi=(x>>s.P)&s.M60
        return (lo^hi) if d else (lo & ~hi & s.M60)
    def nsepA(s,x):
        lo=x&s.M60; hi=(x>>s.P)&s.M60
        return (~lo&s.M60)&hi
    def ncuts(s,d,ws):
        r=0
        for w in ws: r|=s.nsep(d,w)
        return r
    def disjPairGo(s,ws,r0,sA):
        M60=s.M60
        if not ws: return (r0|sA)==M60
        w=ws[0]; tl=ws[1:]
        if (r0|sA)==M60: return True
        w0=s.nsep(False,w); wA=s.nsepA(w); suf=s.ncuts(True,tl)
        r1=r0|w0; s1=sA|wA
        A=lambda: s.disjPairGo(tl,r1,sA) if (r1|sA|suf)==M60 else False
        B=lambda: s.disjPairGo(tl,r0,s1) if (r0|s1|suf)==M60 else False
        if r1==r0: return B()
        if s1==sA: return A()
        return A() or B()
    def disjPair(s,ws):
        return True if s.ncuts(False,ws)==s.M60 else s.disjPairGo(ws,0,0)
    def isFresh(s,w,ws): return w!=0 and w!=s.M2 and w not in ws
    @staticmethod
    def ins(w,l):
        for i,x in enumerate(l):
            if w<=x: return l[:i]+[w]+l[i:]
        return l+[w]
    def keepChk(s,chkT,chkS,c):
        if chkT: return [c] if s.ncuts(False,c)==s.M60 else []
        if chkS: return [c] if s.disjPair(c) else []
        return [c]
    def kidsBOne(s,d,mx,sz,ws,a,b,sa,sb,base,r,w):
        if not s.isFresh(w,ws): return []
        M60=s.M60; ins=s.ins; nw=s.nsep(d,w); out=[]
        if sz-1<=mx and (nw|base)==M60: out+=s.keepChk(False,d and sz==mx,ins(w,r))
        if sz<=mx and (nw|base|sa)==M60: out+=s.keepChk(d and sz==mx,d and sz+1==mx,ins(w,ins(a,r)))
        if sz<=mx and (nw|base|sb)==M60: out+=s.keepChk(d and sz==mx,d and sz+1==mx,ins(w,ins(b,r)))
        if sz+1<=mx: out+=s.keepChk(d and sz+1==mx,d and sz+2==mx,ins(w,ins(a,ins(b,r))))
        return out
    def outerKids(s,d,mx,sz,ws):
        out=[]; pre=[]; preCut=0
        for ia,a in enumerate(ws):
            rest=ws[ia+1:]; sa=s.nsep(d,a)
            mid=[]; midCut=0
            for ib,b in enumerate(rest):
                post=rest[ib+1:]; sb=s.nsep(d,b)
                base=preCut|midCut|s.ncuts(d,post)
                r=pre[::-1]+mid[::-1]+post
                out+=s.kidsBOne(d,mx,sz,ws,a,b,sa,sb,base,r,a&b)
                out+=s.kidsBOne(d,mx,sz,ws,a,b,sa,sb,base,r,a|b)
                mid=[b]+mid; midCut|=sb
            pre=[a]+pre; preCut|=sa
        return out
    def uKids(s,d,mx,sz,ws):
        out=[]; pre=[]; preCut=0
        for ia,a in enumerate(ws):
            post=ws[ia+1:]; base=preCut|s.ncuts(d,post); r=pre[::-1]+post
            w=s.M2^a
            if s.isFresh(w,ws):
                if sz<=mx and (s.nsep(d,w)|base)==s.M60: out+=s.keepChk(d and sz==mx,d and sz+1==mx,s.ins(w,r))
                if sz+1<=mx: out+=s.keepChk(d and sz+1==mx,d and sz+2==mx,s.ins(w,s.ins(a,r)))
            pre=[a]+pre; preCut|=s.nsep(d,a)
        return out
    def kidsL(s,k1,ws):
        sz=len(ws); cap=k1+2
        if (not s.NT) or sz==cap:
            return s.outerKids(False,k1+1,sz,ws) if s.ncuts(False,ws)==s.M60 else []
        return s.outerKids(True,k1+1,sz,ws)+s.uKids(True,k1+1,sz,ws)
    def reach1(s,ws):
        if len(ws)==1: return ws[0]==s.M60 or (s.NT and ws[0]==s.NGOAL)
        if len(ws)==2: a,b=ws; return (a&b)==s.M60 or (a|b)==s.M60
        return False
    def nopt(s,n,ws):
        s.cnt+=1
        if n==0: return ws==[s.M60]
        if n==1: return s.reach1(ws)
        if ws==[s.M60]: return True
        for c in s.kidsL(n-1,ws):
            if s.nopt(n-1,c): return True
        return False
    def okRoot(s,l,K1):
        if not l or len(l)>K1+1: return False
        if s.ncuts(s.NT and len(l)!=K1+1,l)!=s.M60: return False
        if s.NT and len(l)==K1: return s.disjPair(l)
        return True
    def roots(s,K1):
        subs=[[]]
        for x in s.INP: subs=subs+[t+[x] for t in subs]
        return [l for l in subs if s.okRoot(l,K1)]
if __name__=='__main__':
    import time
    T=int(sys.argv[1]); K1=int(sys.argv[2])
    s=S(T); R=s.roots(K1); print('roots',len(R),flush=True)
    for i,l in enumerate(R):
        t=time.time(); s.cnt=0; v=s.nopt(K1,l); print(i,len(l),v,s.cnt,'%.1fs'%(time.time()-t),flush=True)
