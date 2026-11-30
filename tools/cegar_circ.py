# CEGAR exact synthesis for a single-output function of n inputs given as a Python predicate on bit list x.
# Gates: AND/OR of two earlier wires (a<b), NOT of one (unless MONO=1). Operand selectors are one-hot
# per operand (small encoding: ~ S*(n+S) clauses per row), rows added lazily from counterexamples.
# Usage: [MONO=0] [SOLVER=cadical153] [SEED=1] python3 tools/cegar_circ.py <n> "<python expr in x>" <S> [init rows file]
# Prints: SAT gates (op,a,b) with output = last gate, or UNSAT (on the current row set: then UNSAT overall).
import sys, os, random, itertools, time
from pysat.solvers import Solver
n=int(sys.argv[1]); FX=eval("lambda x: bool("+sys.argv[2]+")"); S=int(sys.argv[3])
MONO=os.environ.get('MONO','0')=='1'
random.seed(int(os.environ.get('SEED','1')))
cnt=[0]
def nv(): cnt[0]+=1; return cnt[0]
sv=Solver(name=os.environ.get('SOLVER','cadical153'))
W=n+S
A={};B={};OP={}
for g in range(S):
    w=n+g
    A[g]=[nv() for a in range(w)]; B[g]=[nv() for b in range(w)]
    for L in (A[g],B[g]):
        sv.add_clause(L)
        for i in range(len(L)):
            for j in range(i): sv.add_clause([-L[i],-L[j]])
    OP[g]={o:nv() for o in (['and','or'] if MONO else ['and','or','not'])}
    ops=list(OP[g].values()); sv.add_clause(ops)
    for i in range(len(ops)):
        for j in range(i): sv.add_clause([-ops[i],-ops[j]])
    # a<b for and/or; for not, b = a (ignored) -> force b=a
    for a in range(w):
        for b in range(w):
            if b<=a: sv.add_clause([-A[g][a],-B[g][b],OP[g].get('not',0)] if not MONO and b==a else [-A[g][a],-B[g][b]] if b<a else ([-A[g][a],-B[g][b],OP[g]['not']] if not MONO else [-A[g][a],-B[g][b]]))
            elif not MONO: sv.add_clause([-A[g][a],-B[g][b],-OP[g]['not']])
# every gate but last used
for g in range(S-1):
    w=n+g
    sv.add_clause([A[h][w] for h in range(g+1,S)]+[B[h][w] for h in range(g+1,S) ])
rows=[]
def addrow(r):
    xs=[(r>>i)&1 for i in range(n)]
    val=[None]*W
    for i in range(n): val[i]=bool(xs[i])
    for g in range(S):
        w=n+g; o=nv(); va=nv(); vb=nv(); val[w]=o
        for a in range(w):
            if isinstance(val[a],bool): sv.add_clause([-A[g][a], va if val[a] else -va])
            else: sv.add_clause([-A[g][a],-val[a],va]); sv.add_clause([-A[g][a],val[a],-va])
            if isinstance(val[a],bool): sv.add_clause([-B[g][a], vb if val[a] else -vb])
            else: sv.add_clause([-B[g][a],-val[a],vb]); sv.add_clause([-B[g][a],val[a],-vb])
        p=OP[g]['and']; sv.add_clause([-p,-o,va]); sv.add_clause([-p,-o,vb]); sv.add_clause([-p,o,-va,-vb])
        p=OP[g]['or']; sv.add_clause([-p,o,-va]); sv.add_clause([-p,o,-vb]); sv.add_clause([-p,-o,va,vb])
        if not MONO:
            p=OP[g]['not']; sv.add_clause([-p,o,va]); sv.add_clause([-p,-o,-va])
    out=val[W-1]; sv.add_clause([out] if FX(xs) else [-out]); rows.append(r)
init=[]
if len(sys.argv)>4: init=[int(t) for t in open(sys.argv[4]).read().split()]
for r in init: addrow(r)
for r in random.sample(range(1<<n),min(int(os.environ.get('NRAND','30')),1<<n)): addrow(r)
t0=time.time(); it=0
while True:
    it+=1
    if not sv.solve(): print('UNSAT rows',len(rows),'time',int(time.time()-t0)); break
    m=set(l for l in sv.get_model() if l>0)
    gates=[]
    for g in range(S):
        a=[i for i,v in enumerate(A[g]) if v in m][0]; b=[i for i,v in enumerate(B[g]) if v in m][0]
        op=[o for o,v in OP[g].items() if v in m][0]; gates.append((op,a,b))
    bad=[]
    for r in range(1<<n):
        val=[(r>>i)&1 for i in range(n)]
        for op,a,b in gates:
            val.append(val[a]&val[b] if op=='and' else val[a]|val[b] if op=='or' else 1-val[a])
        if bool(val[-1])!=FX([(r>>i)&1 for i in range(n)]): bad.append(r)
    if not bad: print('SAT',gates,'rows',len(rows),'time',int(time.time()-t0)); break
    for r in random.sample(bad,min(len(bad),int(os.environ.get('ADD','8')))): addrow(r)
    if it%20==0 or os.environ.get('VERBOSE'): print('iter',it,'rows',len(rows),'time',int(time.time()-t0),flush=True)
