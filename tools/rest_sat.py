# Rest-of-table SAT for RepSizeAtMost (one-a-side, AND/OR): fixed gates FIX (python list of (op,a,b), wires 0..n+m-1 inputs)
# whose last wire F covers part of the table; find S new AND/OR gates (may read inputs and fixed wires) whose last gate g
# satisfies g OR F = table on all n*m promise points. Total size = len(FIX) + S + 1.
# Usage: FIX="[...]" [SOLVER=cadical153] python3 tools/rest_sat.py n m mask S
import sys, os, ast
from pysat.solvers import Solver
n,m,mask,S=map(int,sys.argv[1:5]); N=n+m
FIX=ast.literal_eval(os.environ.get('FIX','[]'))
pts=[(u,v) for u in range(n) for v in range(m)]
tv=[(mask>>(m*u+v))&1 for u,v in pts]
base=[]
for (u,v) in pts:
    w=[int(i==u) for i in range(n)]+[int(j==v) for j in range(m)]
    for o,a,b in FIX: w.append(w[a]&w[b] if o=='and' else w[a]|w[b])
    base.append(w)
W0=N+len(FIX)
cov=[base[k][-1] if FIX else 0 for k in range(len(pts))]
assert all(tv[k] or not cov[k] for k in range(len(pts))), 'fixed part covers a zero'
# drop duplicate / constant base wires to shrink choices
cnt=[0]
def nv(): cnt[0]+=1; return cnt[0]
cl=[]
val={}
for g in range(S):
    for k in range(len(pts)): val[W0+g,k]=nv()
def V(w,k): return bool(base[k][w]) if w<W0 else val[w,k]
sel={}
for g in range(S):
    w=W0+g; lits=[]
    for a in range(w):
        for b in range(a+1,w):
            for op in ('and','or'):
                s=nv(); sel[g,(op,a,b)]=s; lits.append(s)
    cl.append(lits)
    from pysat.card import CardEnc
    enc=CardEnc.atmost(lits=lits,bound=1,top_id=cnt[0],encoding=1); cnt[0]=max(cnt[0],enc.nv); cl+=enc.clauses
    for a in range(w):
        for b in range(a+1,w):
            for op in ('and','or'):
                s=sel[g,(op,a,b)]
                for k in range(len(pts)):
                    o=val[w,k]; va=V(a,k); vb=V(b,k)
                    ca=isinstance(va,bool); cb=isinstance(vb,bool)
                    if ca and cb:
                        r=(va and vb) if op=='and' else (va or vb); cl.append([-s, o if r else -o]); continue
                    if ca or cb:
                        c,l=(va,vb) if ca else (vb,va)
                        if op=='and':
                            if c: cl+=[[-s,-l,o],[-s,l,-o]]
                            else: cl.append([-s,-o])
                        else:
                            if c: cl.append([-s,o])
                            else: cl+=[[-s,-l,o],[-s,l,-o]]
                        continue
                    if op=='and': cl+=[[-s,-va,-vb,o],[-s,va,-o],[-s,vb,-o]]
                    else: cl+=[[-s,va,vb,-o],[-s,-va,o],[-s,-vb,o]]
out=W0+S-1
for k in range(len(pts)):
    if not tv[k]: cl.append([-val[out,k]])
    elif not cov[k]: cl.append([val[out,k]])
# new gates used (except output)
for g in range(S-1):
    w=W0+g; cl.append([s for (h,ch),s in sel.items() if h>g and (ch[1]==w or ch[2]==w)])
print('vars',cnt[0],'clauses',len(cl),flush=True)
with Solver(name=os.environ.get('SOLVER','cadical153'),bootstrap_with=cl) as sv:
    if sv.solve():
        mm=set(l for l in sv.get_model() if l>0)
        res=[ch for (g,ch),s in sorted(sel.items()) if s in mm]
        full=FIX+res+([('or',W0-1,W0+S-1)] if FIX else [])
        print('SAT',full)
    else: print('UNSAT')
