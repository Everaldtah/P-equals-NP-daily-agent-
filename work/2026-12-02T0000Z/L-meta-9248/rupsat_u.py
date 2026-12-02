# rupsat.py L R : SAT search for a RUP run of L learned clauses (last = empty) refuting PHP(5,4), UP depth <= R rounds
import sys,itertools,os
from pysat.solvers import Solver
L,R=int(sys.argv[1]),int(sys.argv[2])
NP,NH=5,4
V=NP*NH
def var(p,h): return p*NH+h
lits=[(v,s) for v in range(V) for s in (True,False)]   # literal = (var, sign) ; true if x_v == s
LI={l:i for i,l in enumerate(lits)}
neg=lambda l:(l[0],not l[1])
F=[[ (var(p,h),True) for h in range(NH)] for p in range(NP)]
F+=[[(var(p,h),False),(var(q,h),False)] for h in range(NH) for p in range(NP) for q in range(p+1,NP)]
cnt=[0]
def nv(): cnt[0]+=1; return cnt[0]
cl=[]
inC=[[nv() for l in lits] for t in range(L)]   # literal l in learned clause t
for t in range(L):
    for v in range(V): cl.append([-inC[t][LI[(v,True)]],-inC[t][LI[(v,False)]]])
for l in lits: cl.append([-inC[L-1][LI[l]]])
US=os.environ.get("USIGN","1")=="1"
for l in lits: cl.append([inC[L-2][LI[l]]] if l==(0,US) else [-inC[L-2][LI[l]]])
def AND(xs):
    y=nv()
    for x in xs: cl.append([-y,x])
    cl.append([y]+[-x for x in xs]); return y
def OR(xs):
    y=nv()
    for x in xs: cl.append([y,-x])
    cl.append([-y]+xs); return y
TRUE=nv(); cl.append([TRUE])
for s in range(L):
    # f[r][l]: literal l made true by round r (assumption: negations of C_s literals)
    f=[[inC[s][LI[neg(l)]] for l in lits]]
    for r in range(1,R+1):
        prev=f[-1]; cur=[]
        for l in lits:
            terms=[prev[LI[l]]]
            for D in F:
                if l in D:
                    others=[prev[LI[neg(m)]] for m in D if m!=l]
                    terms.append(AND(others) if others else TRUE)
            for t in range(s):
                # learned clause t gives l if l in C_t and every other literal of C_t is false
                g=[inC[t][LI[l]]]
                for m in lits:
                    if m==l: continue
                    # not in C_t, or neg(m) forced
                    z=nv(); cl.append([-z,-inC[t][LI[m]],prev[LI[neg(m)]]]); cl.append([z,inC[t][LI[m]]]); cl.append([z,-prev[LI[neg(m)]]])
                    g.append(z)
                terms.append(AND(g))
            cur.append(OR(terms))
        f.append(cur)
    last=f[-1]
    confl=[]
    for D in F: confl.append(AND([last[LI[neg(m)]] for m in D]))
    for t in range(s):
        g=[]
        for m in lits:
            z=nv(); cl.append([-z,-inC[t][LI[m]],last[LI[neg(m)]]]); cl.append([z,inC[t][LI[m]]]); cl.append([z,-last[LI[neg(m)]]])
            g.append(z)
        confl.append(AND(g))
    cl.append(confl)
from pysat.card import CardEnc,EncType
W=int(os.environ.get("W","4"))
for t in range(L):
    e=CardEnc.atmost(lits=inC[t],bound=W,top_id=cnt[0],encoding=EncType.seqcounter); cl.extend(e.clauses); cnt[0]=max(cnt[0],e.nv)
print("vars",cnt[0],"clauses",len(cl),flush=True)
sol=Solver(name=os.environ.get('SOLVER','cadical153'),bootstrap_with=cl)
if sol.solve():
    m=set(x for x in sol.get_model() if x>0)
    for t in range(L):
        C=[l for l in lits if inC[t][LI[l]] in m]
        print('C%d'%t,[(l[0]//NH,l[0]%NH,l[1]) for l in C])
    print('SAT')
else: print('UNSAT')
