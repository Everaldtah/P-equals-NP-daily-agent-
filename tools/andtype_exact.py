# Exact least number of binary gates when NOT is free: gates are AND-type
# ((a^pa)&(b^pb))^pr, output = last gate. This is the "binaryCost" lower bound used by merged
# mono7 positive twins (L_meta_115313): if every circuit needs >= m-1 AND-type gates and an AND/OR
# circuit of m exists, a circuit with a NOT gate has size >= m.
# Usage: [SOLVER=cadical153] python3 -u tools/andtype_exact.py n T S [ROWS=comma list of rows]
import sys, os, itertools
from pysat.solvers import Solver
n=int(sys.argv[1]); T=int(eval(sys.argv[2])); S=int(sys.argv[3])
ROWS=list(range(1<<n))
if os.environ.get('ROWS'): ROWS=[int(r) for r in os.environ['ROWS'].split(',')]
cnt=[0]
def nv(): cnt[0]+=1; return cnt[0]
cl=[]
val={}
for g in range(S):
    for k in ROWS: val[n+g,k]=nv()
def V(w,k): return val[w,k]
CONST={}
def lit(w,k):
    if w<n: return None
    return val[w,k]
pa=[nv() for g in range(S)]; pb=[nv() for g in range(S)]; pr=[nv() for g in range(S)]
sel=[]
for g in range(S):
    w=n+g
    pairs=[(a,b) for a in range(w) for b in range(a+1,w)]
    sv={p:nv() for p in pairs}
    sel.append(sv)
    cl.append(list(sv.values()))
    vs=list(sv.values())
    for i in range(len(vs)):
        for j in range(i+1,len(vs)): cl.append([-vs[i],-vs[j]])
    for k in ROWS:
        ua=nv(); ub=nv(); v=val[w,k]
        for (a,b),s in sv.items():
            for (x,u,p) in ((a,ua,pa[g]),(b,ub,pb[g])):
                if x<n:
                    bit=(k>>x)&1
                    # u = bit xor p
                    if bit: cl += [[-s,u,p],[-s,-u,-p]]
                    else: cl += [[-s,-u,p],[-s,u,-p]]
                else:
                    X=val[x,k]
                    cl += [[-s,-X,-p,-u],[-s,-X,p,u],[-s,X,-p,u],[-s,X,p,-u]]
        # v = (ua & ub) xor pr
        t=nv()
        cl += [[-t,ua],[-t,ub],[t,-ua,-ub]]
        P=pr[g]
        cl += [[-P,-t,-v],[-P,t,v],[P,-t,v],[P,t,-v]]
    # every gate except last must be used later (no dead gates)
for g in range(S-1):
    w=n+g
    users=[sel[h][p] for h in range(g+1,S) for p in sel[h] if w in p]
    cl.append(users)
last=n+S-1
for k in ROWS:
    cl.append([val[last,k]] if (T>>k)&1 else [-val[last,k]])
# symmetry: pa<=pb style not added; gate order: sel index nondecreasing on second operand
s=Solver(name=os.environ.get('SOLVER','cadical153'),bootstrap_with=cl)
r=s.solve()
if not r: print('UNSAT'); sys.exit()
m=set(x for x in s.get_model() if x>0)
out=[]
for g in range(S):
    for (a,b),sv in sel[g].items():
        if sv in m: out.append(((a,b),int(pa[g] in m),int(pb[g] in m),int(pr[g] in m)))
print('SAT',out)
