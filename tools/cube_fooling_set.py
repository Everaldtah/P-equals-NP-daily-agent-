import sys,itertools
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
N=int(sys.argv[1])+int(sys.argv[2])*4294967296; K=int(sys.argv[3])
ones=sorted(x for x in range(64) if (N>>x)&1)
cubes=[]
for c in itertools.product(range(3),repeat=6):
    pts=[x for x in range(64) if all(c[i]==2 or c[i]==((x>>i)&1) for i in range(6))]
    if all((N>>p)&1 for p in pts): cubes.append(pts)
v={x:i+1 for i,x in enumerate(ones)}
cl=[]
for pts in cubes:
    for a,b in itertools.combinations(pts,2): cl.append([-v[a],-v[b]])
card=CardEnc.atleast(lits=list(v.values()),bound=K,top_id=len(ones),encoding=EncType.seqcounter)
s=Solver(name='cadical153',bootstrap_with=cl+card.clauses)
if s.solve():
    m=s.get_model(); print('SAT',[x for x in ones if m[v[x]-1]>0])
else: print('UNSAT')
