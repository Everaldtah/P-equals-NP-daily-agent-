# Exact synthesis, several outputs: is there a fan-in-2 circuit with S gates that has a wire equal to each
# n-input truth table T_j (bit index = sum x_i 2^i)? Gates AND(a,b), OR(a,b) (a<b); with MONO=0 also NOT(a).
# MINMAX=1 (with MONO=1): constrain only the minimal-true / maximal-false rows of the outputs (exact for monotone).
# Usage: [MONO=0] [SOLVER=cadical153] python3 tools/tt_multi.py n T1,T2,... S  -> prints gates + output wires, or UNSAT
import sys, os
from pysat.solvers import Solver
n=int(sys.argv[1]); SPEC=[t.split(':') for t in sys.argv[2].split(',')]  # 'T' or 'LO:HI' (any wire with LO <= wire <= HI)
LO=[int(eval(t[0])) for t in SPEC]; HI=[int(eval(t[-1])) for t in SPEC]; TS=LO; S=int(sys.argv[3])
MONO=os.environ.get('MONO','0')=='1'
P=1<<n
ROWS=list(range(P))
if MONO and os.environ.get('MINMAX')=='1':
    # monotone wires equal a monotone f iff they agree on f's minimal true and maximal false rows
    R=set()
    for T,H in zip(LO,HI):
        on=[r for r in range(P) if (T>>r)&1]; off=[r for r in range(P) if not (H>>r)&1]
        R|={r for r in on if not any(q!=r and q&r==q for q in on)}
        R|={r for r in off if not any(q!=r and q|r==q for q in off)}
    ROWS=sorted(R)
cnt=[0]
def nv(): cnt[0]+=1; return cnt[0]
cl=[]; val={}
for g in range(S):
    for k in ROWS: val[n+g,k]=nv()
def V(w,k):
    if w<n: return bool((k>>w)&1)
    return val[w,k]
sel={}
for g in range(S):
    w=n+g; choices=[]
    for a in range(w):
        for b in range(a+1,w):
            for op in ('and','or'): choices.append((op,a,b))
        if not MONO: choices.append(('not',a,a))
    lits=[]
    for ch in choices:
        s=nv(); sel[g,ch]=s; lits.append(s)
    cl.append(lits)
    for i in range(len(lits)):
        for j in range(i): cl.append([-lits[i],-lits[j]])
    for ch in choices:
        s=sel[g,ch]; op,a,b=ch
        for k in ROWS:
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
outsel={}
for j,T in enumerate(TS):
    f=[(T>>k)&1 for k in range(P)]; hi=[(HI[j]>>k)&1 for k in range(P)]
    lits=[]
    for w in range(n+S):
        if w<n:
            if all((not f[k] or (k>>w)&1) and (hi[k] or not (k>>w)&1) for k in ROWS):
                s=nv(); outsel[j,w]=s; lits.append(s)
            continue
        s=nv(); outsel[j,w]=s; lits.append(s)
        for k in ROWS:
            if f[k]: cl.append([-s, val[w,k]])
            elif not hi[k]: cl.append([-s, -val[w,k]])
    cl.append(lits)
with Solver(name=os.environ.get('SOLVER','cadical153'),bootstrap_with=cl) as sv:
    if sv.solve():
        m=set(l for l in sv.get_model() if l>0)
        res=[ch for (g,ch),s in sorted(sel.items()) if s in m]
        outs=[min(w for (jj,w),s in outsel.items() if jj==j and s in m) for j in range(len(TS))]
        print('SAT',res,'OUT',outs)
    else: print('UNSAT')
