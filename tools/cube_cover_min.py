# least number of subcubes (inside the table) whose union is the table; 6 variables, 729 cubes
import sys,itertools
from pysat.formula import CNF
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
N=int(sys.argv[1])+int(sys.argv[2])*4294967296; K=int(sys.argv[3])
ones={x for x in range(64) if (N>>x)&1}
cubes=[]
for c in itertools.product(range(3),repeat=6):
    pts=[x for x in range(64) if all(c[i]==2 or c[i]==((x>>i)&1) for i in range(6))]
    if all(p in ones for p in pts): cubes.append((c,set(pts)))
# keep maximal cubes only
mx=[c for c in cubes if not any(c[1]<d[1] for d in cubes)]
print('ones',len(ones),'cubes inside',len(cubes),'maximal',len(mx))
cl=[[i+1 for i,(c,p) in enumerate(mx) if x in p] for x in sorted(ones)]
card=CardEnc.atmost(lits=list(range(1,len(mx)+1)),bound=K,top_id=len(mx),encoding=EncType.seqcounter)
s=Solver(name='cadical153',bootstrap_with=cl+card.clauses)
if s.solve():
    m=set(v for v in s.get_model() if v>0)
    sel=[mx[i][0] for i in range(len(mx)) if i+1 in m]
    print('SAT',len(sel)); print(sel)
else: print('UNSAT',K)
