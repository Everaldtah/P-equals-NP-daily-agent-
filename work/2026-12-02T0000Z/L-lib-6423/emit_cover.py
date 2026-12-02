# emit_cover.py <skeleton.lean> low high k : find a cover of <= k cubes (SAT) and write the proof into the skeleton
import sys,itertools,re
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
sk,lo,hi,K=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4])
N=lo+hi*4294967296
ones={x for x in range(64) if (N>>x)&1}
cubes=[]
for c in itertools.product(range(3),repeat=6):
    pts=[x for x in range(64) if all(c[i]==2 or c[i]==((x>>i)&1) for i in range(6))]
    if all(p in ones for p in pts): cubes.append((c,set(pts)))
mx=[c for c in cubes if not any(c[1]<d[1] for d in cubes)]
cl=[[i+1 for i,(c,p) in enumerate(mx) if x in p] for x in sorted(ones)]
card=CardEnc.atmost(lits=list(range(1,len(mx)+1)),bound=K,top_id=len(mx),encoding=EncType.seqcounter)
s=Solver(name='cadical153',bootstrap_with=cl+card.clauses)
if not s.solve(): print('UNSAT',K); sys.exit(1)
m=set(v for v in s.get_model() if v>0)
sel=[mx[i][0] for i in range(len(mx)) if i+1 in m]
print('SAT',len(sel),sel)
txt=open(sk).read()
cov='{'+', '.join('![%s]'%', '.join(map(str,c)) for c in sel)+'}'
proof='''by
  show ∃ cover : Finset (Fin 6 → Fin 3), _
  refine ⟨%s, by decide, ?_⟩
  decide
''' % cov
txt=txt.replace('by\n  sorry\n',proof)
open(sk,'w').write(txt); print('written',sk)
