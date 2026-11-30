# Exact SAT for one-a-side RepSizeAtMost circuits of the 3-layer shape:
#   G OR gates over the n+m literals (wires = literal sets), then k products AND(wire c_p, wire d_p),
#   then an OR tree of the k products.  Size = G + 2k - 1.
# Product p at promise point (u,v) = (u in S_c or v in S_c) and (u in S_d or v in S_d).
# Usage: [SOLVER=cadical153] [T=3] python3 tools/layered_sat.py n m mask G k   -> SAT gate list (wires 0..n+m-1 inputs) / UNSAT
# T=3 allows products of up to 3 crosses (each extra cross costs one more AND): then size = G + sum(t_p - 1) + k - 1 with budget
# BUDGET (env) on the ANDs; default T=2.
import sys, os
from pysat.solvers import Solver
from pysat.card import CardEnc
n,m,mask,G,K=map(int,sys.argv[1:6]); L=n+m
A=[[(mask>>(m*u+v))&1 for v in range(m)] for u in range(n)]
cnt=[0]
def nv(): cnt[0]+=1; return cnt[0]
cl=[]
def onehot(lits):
    cl.append(list(lits))
    enc=CardEnc.atmost(lits=list(lits),bound=1,top_id=cnt[0],encoding=1); cnt[0]=max(cnt[0],enc.nv); cl.extend(enc.clauses)
W=L+G
s={}
TRUE=nv(); cl.append([TRUE])
for w in range(L):
    for l in range(L): s[w,l]=TRUE if l==w else -TRUE
gsel=[]
for j in range(G):
    w=L+j
    for l in range(L): s[w,l]=nv()
    Aj=[nv() for _ in range(w)]; Bj=[nv() for _ in range(w)]
    onehot(Aj); onehot(Bj)
    for i in range(w):
        for i2 in range(i+1): cl.append([-Aj[i2] if False else -Aj[i],-Bj[i2]])  # need a<b: forbid b<=a
    ta=[nv() for _ in range(L)]; tb=[nv() for _ in range(L)]
    for i in range(w):
        for l in range(L):
            cl+=[[-Aj[i],-s[i,l],ta[l]],[-Aj[i],s[i,l],-ta[l]],[-Bj[i],-s[i,l],tb[l]],[-Bj[i],s[i,l],-tb[l]]]
    for l in range(L):
        cl+=[[-ta[l],s[w,l]],[-tb[l],s[w,l]],[-s[w,l],ta[l],tb[l]]]
    gsel.append((Aj,Bj))
VG=int(os.environ.get('VG','0'))
msel=[]; gam=[]
for h in range(VG):
    Mh=[nv() for _ in range(W)]; onehot(Mh); gl=[nv() for _ in range(L)]
    for i in range(W):
        for l in range(L): cl+=[[-Mh[i],-s[i,l],gl[l]],[-Mh[i],s[i,l],-gl[l]]]
    msel.append(Mh); gam.append(gl)
memb=[]
psel=[]
z={}
for p in range(K):
    mb=[nv() for _ in range(VG+1)]; onehot(mb); memb.append(mb)
    C=[nv() for _ in range(W)]; D=[nv() for _ in range(W)]
    onehot(C); onehot(D)
    al=[nv() for _ in range(L)]; be=[nv() for _ in range(L)]
    for i in range(W):
        for l in range(L):
            for sel,t in ((C,al),(D,be)):
                cl+=[[-sel[i],-s[i,l],t[l]],[-sel[i],s[i,l],-t[l]]]
    for u in range(n):
        for v in range(m):
            a1,a2,b1,b2=al[u],al[n+v],be[u],be[n+v]
            if not A[u][v]:
                cl+=[[-mb[0],-a1,-b1],[-mb[0],-a1,-b2],[-mb[0],-a2,-b1],[-mb[0],-a2,-b2]]
                for h in range(VG):
                    g1,g2=gam[h][u],gam[h][n+v]
                    for x in (a1,a2):
                        for y in (b1,b2):
                            for zg in (g1,g2): cl.append([-mb[h+1],-x,-y,-zg])
            else:
                zz=nv(); z[p,u,v]=zz
                cl+=[[-zz,a1,a2],[-zz,b1,b2]]
                for h in range(VG): cl.append([-zz,-mb[h+1],gam[h][u],gam[h][n+v]])
    psel.append((C,D))
for u in range(n):
    for v in range(m):
        if A[u][v]: cl.append([z[p,u,v] for p in range(K)])
if os.environ.get('SB','1')=='1':
    for C,D in psel:
        for i in range(W):
            for i2 in range(i+1): cl.append([-D[i2],-C[i]])   # c < d
    for p in range(K-1):
        C1=psel[p][0]; C2=psel[p+1][0]
        for i in range(W):
            for i2 in range(i): cl.append([-C1[i],-C2[i2]])   # c_p <= c_{p+1}
    for j in range(G):
        w=L+j
        users=[gsel[h][0][w] for h in range(j+1,G)]+[gsel[h][1][w] for h in range(j+1,G)]+[C[w] for C,D in psel]+[D[w] for C,D in psel]
        cl.append(users)
print('vars',cnt[0],'clauses',len(cl),flush=True)
with Solver(name=os.environ.get('SOLVER','cadical153'),bootstrap_with=cl) as sv:
    if not sv.solve(): print('UNSAT'); sys.exit()
    M=set(l for l in sv.get_model() if l>0)
    gates=[]
    for j,(Aj,Bj) in enumerate(gsel):
        a=[i for i in range(len(Aj)) if Aj[i] in M][0]; b=[i for i in range(len(Bj)) if Bj[i] in M][0]
        gates.append(('or',a,b))
    groups={}
    for p,(C,D) in enumerate(psel):
        c=[i for i in range(W) if C[i] in M][0]; d=[i for i in range(W) if D[i] in M][0]
        h=[i for i in range(VG+1) if memb[p][i] in M][0]
        gates.append(('and',min(c,d),max(c,d))); groups.setdefault(h,[]).append(L+len(gates)-1)
    outs=[]
    for h,lst in sorted(groups.items()):
        while len(lst)>1:
            a=lst.pop(0); b=lst.pop(0); gates.append(('or',a,b)); lst.append(L+len(gates)-1)
        if h==0: outs.append(lst[0])
        else:
            mw=[i for i in range(W) if msel[h-1][i] in M][0]
            gates.append(('and',min(mw,lst[0]),max(mw,lst[0]))); outs.append(L+len(gates)-1)
    while len(outs)>1:
        a=outs.pop(0); b=outs.pop(0); gates.append(('or',a,b)); outs.append(L+len(gates)-1)
    # verify
    ok=True
    for u in range(n):
        for v in range(m):
            w=[int(i==u) for i in range(n)]+[int(j==v) for j in range(m)]
            for o,a,b in gates: w.append(w[a]&w[b] if o=='and' else w[a]|w[b])
            ok&= w[-1]==A[u][v]
    print('SAT' if ok else 'BADCHECK',gates)
