# Exact synthesis: is there a fan-in-2 circuit with S gates computing the n-input truth table T
# (bit index = sum x_i 2^i)? Gates: AND(a,b), OR(a,b) (a<b), and with MONO=0 also NOT(a).
# Usage: [MONO=1] [SOLVER=cadical153] python3 tools/tt_exact.py n T S   -> prints gates or UNSAT
import sys, os, itertools
from pysat.solvers import Solver
n=int(sys.argv[1]); T=int(eval(sys.argv[2])); S=int(sys.argv[3])
MONO=os.environ.get('MONO','1')=='1'
P=1<<n
f=[(T>>k)&1 for k in range(P)]
cnt=[0]
def nv(): cnt[0]+=1; return cnt[0]
cl=[]
val={}
for g in range(S):
    for k in range(P): val[n+g,k]=nv()
def V(w,k):  # literal or constant
    if w<n: return bool((k>>w)&1)
    return val[w,k]
sel={}; ops={}
for g in range(S):
    w=n+g
    choices=[]
    for a in range(w):
        for b in range(a+1,w):
            for op in ('and','or'):
                choices.append((op,a,b))
        if not MONO: choices.append(('not',a,a))
    lits=[]
    for ch in choices:
        s=nv(); sel[g,ch]=s; lits.append(s)
    cl.append(lits)
    for i in range(len(lits)):
        for j in range(i):
            cl.append([-lits[i],-lits[j]])
    for ch in choices:
        s=sel[g,ch]; op,a,b=ch
        for k in range(P):
            o=val[w,k]; va=V(a,k); vb=V(b,k)
            for x in (0,1):
                if isinstance(va,bool) and va!=bool(x): continue
                for y in (0,1):
                    if isinstance(vb,bool) and vb!=bool(y): continue
                    if op=='not' and x!=y: continue
                    r = (x&y) if op=='and' else (x|y) if op=='or' else 1-x
                    c=[-s]
                    if not isinstance(va,bool): c.append(-va if x else va)
                    if op!='not' and not isinstance(vb,bool): c.append(-vb if y else vb)
                    c.append(o if r else -o)
                    cl.append(c)
    # every non-output gate used later
    if g<S-1:
        users=[sel[h,ch] for h in range(g+1,S) for ch in [c for c in sel if False]]
out=n+S-1
for k in range(P): cl.append([val[out,k] if f[k] else -val[out,k]])
# used-gate constraint
for g in range(S-1):
    w=n+g
    cl.append([s for (h,ch),s in sel.items() if h>g and (ch[1]==w or ch[2]==w)])
# symmetry: gate order by first operand nondecreasing-ish skipped
with Solver(name=os.environ.get('SOLVER','cadical153'),bootstrap_with=cl) as sv:
    if sv.solve():
        m=set(l for l in sv.get_model() if l>0)
        res=[ch for (g,ch),s in sorted(sel.items()) if s in m]
        print('SAT',res)
    else: print('UNSAT')
