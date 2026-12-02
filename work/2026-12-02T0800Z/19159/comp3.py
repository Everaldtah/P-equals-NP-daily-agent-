import itertools
n=3
def canon(M):
    best=None
    for t in (0,1):
        for rp in itertools.permutations(range(n)):
            for cp in itertools.permutations(range(n)):
                v=0
                for u in range(n):
                    for w in range(n):
                        a,b=(rp[u],cp[w]); bit=(M>>(n*a+b))&1 if not t else (M>>(n*b+a))&1
                        v|=bit<<(n*u+w)
                if best is None or v<best: best=v
    return best
m={}
for l in open('sweep3.log'):
    t=l.split(); m[int(t[0])]=int(t[2])
m[0]=0; m[511]=1
for M in sorted(m):
    c=canon(511^M); print(M,m[M],c,m.get(c),m.get(c,99)-m[M])
