# pure AND-of-crosses: cover zeros of A by zero-rectangles; cross_i = literals outside the rectangle
import itertools, random, sys
sys.path.insert(0,'../../../tools')
n=m=8; mask=525294032877098160
A=[[(mask>>(8*u+v))&1 for v in range(8)] for u in range(8)]
Z=[(u,v) for u in range(8) for v in range(8) if not A[u][v]]
rects=[]
for r in range(1,9):
    for R in itertools.combinations(range(8),r):
        C=tuple(v for v in range(8) if all(not A[u][v] for u in R))
        if C: rects.append((R,C))
# keep maximal
mx=[x for x in rects if not any(y!=x and set(x[0])<=set(y[0]) and set(x[1])<=set(y[1]) for y in rects)]
mx.sort(key=lambda x:-(len(x[0])+len(x[1])))
print(len(mx),[ (len(R),len(C)) for R,C in mx[:20]])
rng=random.Random(int(sys.argv[1]) if len(sys.argv)>1 else 0)
def paar(targets):
    reps=[set(t) for t in targets if len(t)>1]; nb=16; g=0
    while True:
        cnt={}
        for r in reps:
            l=sorted(r)
            for a in range(len(l)):
                for b in range(a+1,len(l)): cnt[(l[a],l[b])]=cnt.get((l[a],l[b]),0)+1
        if not cnt: return g
        mxc=max(cnt.values()); a,b=rng.choice([p for p,c in cnt.items() if c==mxc]); new=nb; nb+=1; g+=1
        for r in reps:
            if a in r and b in r: r.discard(a); r.discard(b); r.add(new)
best=99
for it in range(3000):
    unc=set(Z); cov=[]
    while unc:
        e=rng.choice(sorted(unc)); c=[x for x in mx if e[0] in x[0] and e[1] in x[1]]
        c.sort(key=lambda x:-sum((u,v) in unc for u in x[0] for v in x[1])-rng.random()*3)
        x=c[0]; cov.append(x); unc-={(u,v) for u in x[0] for v in x[1]}
    crosses=[frozenset([u for u in range(8) if u not in R]+[8+v for v in range(8) if v not in C]) for R,C in cov]
    cst=min(paar(crosses) for _ in range(5))+len(cov)-1
    if cst<best: best=cst; print(it,cst,len(cov),cov,flush=True)
