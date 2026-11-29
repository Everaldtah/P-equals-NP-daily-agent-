# SAT search: monotone fan-in-2 AND/OR circuit with S gates on one-a-side inputs (n rows + m cols)
# that has a wire equal to table A (bit m*u+v of mask) and a wire equal to its complement.
# Usage: python3 joint_sat.py <n> <m> <mask> <S>   env SOLVER (default cadical153)
# Prints "SAT <gates> OUT f g" with gates (op,a,b), wires 0..N-1 inputs, gate k = wire N+k.
import sys, os
from pysat.solvers import Solver
from pysat.card import CardEnc
n,m,mask,S=map(int,sys.argv[1:5]); N=n+m
pts=[];tv=[]
for u in range(n):
    for v in range(m):
        pts.append([int(i==u) for i in range(n)]+[int(j==v) for j in range(m)]); tv.append((mask>>(m*u+v))&1)
P=len(pts); W=N+S
cnt=[0]
def nv(): cnt[0]+=1; return cnt[0]
cl=[]
T=nv(); cl.append([T])
def L(w,p):
    if w<N: return T if pts[p][w] else -T
    return val[w,p]
val={}
for g in range(S):
    for p in range(P): val[N+g,p]=nv()
def exactly1(lits):
    enc=CardEnc.equals(lits=lits,bound=1,top_id=cnt[0]); cnt[0]=max(cnt[0],enc.nv); cl.extend(enc.clauses)
SEL={};OPa={}
for g in range(S):
    w=N+g
    pairs=[(i,j) for i in range(w) for j in range(i+1,w)]
    s={pr:nv() for pr in pairs}; SEL[g]=s; exactly1(list(s.values()))
    isand=nv(); OPa[g]=isand
    for (i,j),x in s.items():
        for p in range(P):
            a,b,o=L(i,p),L(j,p),val[w,p]
            # and: o <-> a&b ; or: o <-> a|b
            cl.append([-x,-isand,-o,a]); cl.append([-x,-isand,-o,b]); cl.append([-x,-isand,o,-a,-b])
            cl.append([-x,isand,o,-a]); cl.append([-x,isand,o,-b]); cl.append([-x,isand,-o,a,b])
# every gate used later or is an output (no dead gates) -- optional, skip
# outputs
fo={w:nv() for w in range(N,W)}; go={w:nv() for w in range(W)}
exactly1(list(fo.values())); exactly1(list(go.values()))
for w,x in fo.items():
    for p in range(P): cl.append([-x, L(w,p) if tv[p] else -L(w,p)])
for w,x in go.items():
    for p in range(P):
        l=L(w,p) if not tv[p] else -L(w,p)
        if isinstance(l,int) and abs(l)==T:
            if l==-T: cl.append([-x])
        else: cl.append([-x,l])
if os.environ.get('SYM','1')=='1':
    # each gate is read later or is an output
    for g in range(S):
        w=N+g
        users=[x for h in range(g+1,S) for pr,x in SEL[h].items() if w in pr]
        cl.append(users+[fo[w],go[w]])
    # canonical order: if gate g+1 does not read gate g, pair(g) <= pair(g+1) (pairs ordered by (j,i))
    for g in range(S-1):
        w=N+g
        keys=sorted(SEL[g].keys(),key=lambda pr:(pr[1],pr[0]))
        le={};prev=None
        for k in keys:
            y=nv(); le[k]=y
            cl.append([-y,SEL[g][k]]+([prev] if prev else []))  # y -> sel(k) or le(prev)
            prev=y
        for pr,x in SEL[g+1].items():
            if w in pr: continue
            # pair(g) <= pr : need some key <= pr selected; pr in keys of g since pr wires < w
            cl.append([-x,le[pr]])
s=Solver(name=os.environ.get('SOLVER','cadical153'),bootstrap_with=cl)
if s.solve():
    M=set(l for l in s.get_model() if l>0)
    gates=[]
    for g in range(S):
        pr=[k for k,x in SEL[g].items() if x in M][0]
        gates.append(('and' if OPa[g] in M else 'or',pr[0],pr[1]))
    print('SAT',gates,'OUT',[w for w,x in fo.items() if x in M][0],[w for w,x in go.items() if x in M][0])
else: print('UNSAT')
