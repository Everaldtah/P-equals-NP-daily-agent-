# greedy split search: from the given NAE list, split occurrences into fresh vars while staying unsat (NAE)
import random, sys
from pysat.solvers import Solver
Cl=[[0, 2, 4], [7, 8, 11], [12, 5, 15], [17, 12, 18], [21, 23, 24], [26, 29, 30], [18, 32, 34], [11, 35, 4], [2, 8, 4], [36, 38, 40], [1, 40, 32], [43, 34, 45], [19, 14, 46], [48, 46, 30], [50, 52, 20], [12, 41, 54], [4, 12, 55], [57, 14, 58], [25, 45, 3], [39, 5, 61], [33, 4, 47], [16, 47, 63], [49, 11, 64], [29, 16, 37], [63, 0, 67], [2, 11, 45], [62, 28, 56], [10, 6, 30], [37, 14, 1], [4, 42, 58], [17, 52, 66], [38, 27, 56], [68, 13, 58], [49, 69, 36], [56, 40, 15], [60, 71, 73], [45, 24, 71], [25, 56, 19], [63, 31, 18], [42, 60, 7], [66, 60, 47], [49, 12, 15], [35, 47, 58], [33, 11, 72], [65, 24, 6], [65, 10, 50], [15, 73, 50], [57, 36, 6], [46, 44, 30], [23, 51, 65], [19, 48, 34], [57, 49, 30], [12, 34, 53]]
def cnf(F):
    cl=[]
    for c in F:
        L=[(l//2+1)*(-1 if l%2 else 1) for l in c]
        cl.append(L); cl.append([-x for x in L])
    return cl
def unsat(F):
    with Solver(name='cadical153',bootstrap_with=cnf(F)) as s: return not s.solve()
def nv(F): return len({l//2 for c in F for l in c})
def minimal(F):
    return all(not unsat(F[:i]+F[i+1:]) for i in range(len(F)))
if __name__=="__main__":
    seed=int(sys.argv[1]) if len(sys.argv)>1 else 0
    random.seed(seed)
    F=[c[:] for c in Cl]
    # drop redundant clauses first
    i=0
    while i<len(F):
        G=F[:i]+F[i+1:]
        if unsat(G): F=G
        else: i+=1
    print('after clause removal',len(F),nv(F))
    nxt=max(l//2 for c in F for l in c)+1
    occ=[(i,j) for i in range(len(F)) for j in range(3)]
    random.shuffle(occ)
    for (i,j) in occ:
        if nv(F)>=len(F): break
        v=F[i][j]//2
        if sum(1 for c in F for l in c if l//2==v)<2: continue
        G=[c[:] for c in F]; G[i][j]=2*nxt+F[i][j]%2
        if unsat(G): F=G; nxt+=1
    print('final clauses',len(F),'vars',nv(F),'minimal',minimal(F))
    print(F)
