# Heuristic for RepSizeAtMost (one-a-side promise, AND/OR): cover the n x m table by rectangles,
# pair rectangles into products (Ar u Bc) & (Br u Ac) = Ar x Ac' ... , build the operand unions
# with a greedy shared OR circuit (Paar), cost = OR gates + #products + (#products - 1).
# Usage: python3 tools/rect_prod_ls.py n m mask iters seed  -> prints best cost and a gate list
import sys, random, itertools
n,m,mask=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])
IT=int(sys.argv[4]); rng=random.Random(int(sys.argv[5]))
A=[[ (mask>>(m*u+v))&1 for v in range(m)] for u in range(n)]
E=[(u,v) for u in range(n) for v in range(m) if A[u][v]]
# all rectangles R x C subset of A with R,C nonempty and C = common nbhd subset
rects=set()
for r in range(1,n+1):
    for R in itertools.combinations(range(n),r):
        com=[v for v in range(m) if all(A[u][v] for u in R)]
        for c in range(1,len(com)+1):
            for C in itertools.combinations(com,c):
                rects.add((R,C))
rects=list(rects)
def lits_r(R): return frozenset(R)
def lits_c(C): return frozenset(n+v for v in C)
def paar(targets):
    reps=[set(t) for t in targets if len(t)>1]
    nb=n+m; gates=[]; defs={}
    while True:
        cnt={}
        for r in reps:
            l=sorted(r)
            for a in range(len(l)):
                for b in range(a+1,len(l)):
                    cnt[(l[a],l[b])]=cnt.get((l[a],l[b]),0)+1
        if not cnt: break
        mx=max(cnt.values())
        best=[p for p,c in cnt.items() if c==mx]
        a,b=rng.choice(best)
        new=nb; nb+=1; gates.append(('or',a,b))
        for r in reps:
            if a in r and b in r: r.discard(a); r.discard(b); r.add(new)
    return gates
AUG=float(__import__('os').environ.get('AUG','0.3'))
def pmat_ok(a,b):
    for u in range(n):
        for v in range(m):
            if ((u in a) or (n+v in a)) and ((u in b) or (n+v in b)) and not A[u][v]: return False
    return True
def augment(prods):
    out=[]
    for a,b in prods:
        a=set(a); b=set(b)
        lits=list(range(n+m)); rng.shuffle(lits)
        for l in lits:
            if rng.random()<AUG:
                if rng.random()<0.5:
                    if l not in a and pmat_ok(a|{l},b): a.add(l)
                else:
                    if l not in b and pmat_ok(a,b|{l}): b.add(l)
        out.append((frozenset(a),frozenset(b)))
    return out
def build(prods):
    # prods: list of (opA, opB) frozensets of literals
    if AUG>0 and rng.random()<0.7: prods=augment(prods)
    ops=list(set([p[0] for p in prods]+[p[1] for p in prods]))
    gates=paar(ops)
    # map each op to wire: simulate unions
    N=n+m; sets={i:frozenset([i]) for i in range(N)}
    for k,(o,a,b) in enumerate(gates): sets[N+k]=sets[a]|sets[b]
    inv={}
    for w,s in sets.items(): inv.setdefault(s,w)
    G=list(gates)
    outs=[]
    for (a,b) in prods:
        wa,wb=inv[a],inv[b]
        G.append(('and',min(wa,wb),max(wa,wb))); outs.append(N+len(G)-1)
    while len(outs)>1:
        a=outs.pop(0); b=outs.pop(0); G.append(('or',a,b)); outs.append(N+len(G)-1)
    return G
def check(G):
    N=n+m
    for u in range(n):
        for v in range(m):
            w=[int(i==u) for i in range(n)]+[int(j==v) for j in range(m)]
            for (o,a,b) in G: w.append(w[a]&w[b] if o=='and' else w[a]|w[b])
            if w[-1]!=A[u][v]: return False
    return True
def prods_of(cover,pairs):
    used=set(); P=[]
    for (i,j) in pairs:
        (R1,C1),(R2,C2)=cover[i],cover[j]
        P.append((lits_r(R1)|lits_c(C2), lits_r(R2)|lits_c(C1))); used|={i,j}
    for i,(R,C) in enumerate(cover):
        if i not in used: P.append((lits_r(R),lits_c(C)))
    return P
def valid_pair(r1,r2):
    return not set(r1[0])&set(r2[0]) and not set(r1[1])&set(r2[1])
def random_cover():
    unc=set(E); cov=[]
    while unc:
        e=rng.choice(sorted(unc))
        cands=[r for r in rects if e[0] in r[0] and e[1] in r[1]]
        cands.sort(key=lambda r:-sum((u,v) in unc for u in r[0] for v in r[1])*rng.random())
        r=cands[0]; cov.append(r); unc-={(u,v) for u in r[0] for v in r[1]}
    return cov
def cost(cover,pairs,tries=6):
    best=None
    for _ in range(tries):
        G=build(prods_of(cover,pairs))
        if best is None or len(G)<len(best): best=G
    return best
def random_pairs(cover):
    idx=list(range(len(cover))); rng.shuffle(idx); pairs=[]; used=set()
    for i in idx:
        if i in used: continue
        if rng.random()<0.5: continue
        for j in idx:
            if j!=i and j not in used and valid_pair(cover[i],cover[j]):
                pairs.append((i,j)); used|={i,j}; break
    return pairs
gbest=None
for it in range(IT):
    cov=random_cover(); pr=random_pairs(cov)
    G=cost(cov,pr)
    # local moves: re-pair / replace rect
    for step in range(60):
        cov2=list(cov); pr2=list(pr)
        t=rng.random()
        if t<0.4: pr2=random_pairs(cov2)
        elif t<0.7 and len(cov2)>1:
            k=rng.randrange(len(cov2)); del cov2[k]; pr2=[]
            unc=set(E)-{(u,v) for R,C in cov2 for u in R for v in C}
            while unc:
                e=rng.choice(sorted(unc)); cands=[r for r in rects if e[0] in r[0] and e[1] in r[1]]
                r=rng.choice(cands); cov2.append(r); unc-={(u,v) for u in r[0] for v in r[1]}
            pr2=random_pairs(cov2)
        else:
            k=rng.randrange(len(cov2)); R,C=cov2[k]
            cands=[r for r in rects if set(R)<=set(r[0]) and set(C)<=set(r[1]) or set(r[0])<=set(R) and set(r[1])<=set(C)]
            cov2[k]=rng.choice(cands)
            if set(E)-{(u,v) for R,C in cov2 for u in R for v in C}: continue
        G2=cost(cov2,pr2)
        if len(G2)<=len(G): cov,pr,G=cov2,pr2,G2
    if gbest is None or len(G)<len(gbest):
        gbest=G; assert check(G); print(it,len(G),G,flush=True)
