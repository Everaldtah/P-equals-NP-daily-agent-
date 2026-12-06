# For a digraph M (lists), decide: exist infinite walks from a and b with disjoint vertex sets.
# Equivalent: vertex-disjoint "lassos" (simple path ending in a cycle) from a and from b.
import sys, itertools
sys.setrecursionlimit(10000)
def has_lasso(M, start, banned):
    # can start reach a cycle within the vertices not banned
    if start in banned: return False
    n=len(M); allowed=[v not in banned for v in range(n)]
    # vertices in a cycle-reaching component: iteratively remove sinks
    alive=allowed[:]
    ch=True
    while ch:
        ch=False
        for v in range(n):
            if alive[v] and not any(alive[w] for w in M[v]): alive[v]=False; ch=True
    return alive[start]
def disjoint(M, a, b):
    n=len(M)
    # enumerate lassos from a: DFS simple paths; when an arc goes back to path vertex -> lasso = path set
    path=[a]; onp={a}
    seen=set()
    def dfs(v):
        for w in M[v]:
            if w in onp:
                S=frozenset(onp)
                if S not in seen:
                    seen.add(S)
                    if has_lasso(M,b,S): return True
            elif w!=b:
                onp.add(w); path.append(w)
                if dfs(w): return True
                onp.discard(w); path.pop()
        return False
    if a==b: return False
    return dfs(a)
N=[[1, 9], [2, 11], [3, 4], [4, 12], [5, 14], [6, 7], [7, 15], [0, 8], [0, 17], [1, 10], [1, 2], [2, 3], [4, 13], [4, 5], [5, 6], [7, 16], [7, 8], [0, 1]]
if __name__=='__main__':
    add={0:2,1:3,2:14,3:5,5:3,7:3,8:1,9:2,10:4,11:12,12:0,13:0,14:12,15:8,16:12,17:12}
    base=[N[v]+([add[v]] if v in add else []) for v in range(18)]
    print('base disjoint?',disjoint(base,3,5))
    cex=[]
    for x in range(18):
        if x==4 or x in base[4]: continue
        for y in range(18):
            if y==6 or y in base[6]: continue
            M=[l[:] for l in base]; M[4].append(x); M[6].append(y)
            if not disjoint(M,3,5): cex.append((x,y))
    print('counterexamples (arc 4>x, 6>y):',cex)
