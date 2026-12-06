# add up to 2 copies of given clauses (copies use the same literals initially), then greedy random splits
import random, sys
from fold import Cl, unsat, nv, minimal
seed=int(sys.argv[1]); random.seed(seed); best=None
for trial in range(int(sys.argv[2])):
    F=[c[:] for c in Cl]
    for _ in range(random.choice([1,2])): F.append(random.choice(Cl)[:])
    nxt=37
    occ=[(i,j) for i in range(len(F)) for j in range(3)]; random.shuffle(occ)
    for (i,j) in occ:
        v=F[i][j]//2
        if sum(1 for c in F for l in c if l//2==v)<2: continue
        G=[c[:] for c in F]; G[i][j]=2*nxt+F[i][j]%2
        if unsat(G): F=G; nxt+=1
    d=len(F)-nv(F)
    if best is None or d<best[0]: best=(d,len(F),nv(F)); print('trial',trial,'clauses',len(F),'vars',nv(F),flush=True)
print('best deficiency',best)
