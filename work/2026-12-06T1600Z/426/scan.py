# L-meta-426 scan: for nonconstant g on inputs 2..(1+k) (p=0, q=1 ignored by g), compare exact sizes
import subprocess, os, sys
env=dict(os.environ,MONO='0')
def size(n,T,maxS=12):
    if T in (0,(1<<(1<<n))-1): return 0
    for i in range(n):
        if all(((T>>k)&1)==((k>>i)&1) for k in range(1<<n)): return 0
    for S in range(1,maxS+1):
        r=subprocess.run(['python3','tools/tt_exact.py',str(n),str(T),str(S)],env=env,capture_output=True,text=True)
        if 'UNSAT' not in r.stdout: return S
    return None
k=int(sys.argv[1]); n=2+k
seen=set()
for G in range(1,(1<<(1<<k))-1):
    # canonical-ish: skip if g's table already seen up to nothing (do all)
    Tg=G
    gs=size(k,Tg)
    Tf=0
    for m in range(1<<n):
        x=[(m>>i)&1 for i in range(n)]
        y=sum(x[2+i]<<i for i in range(k))
        g=(Tg>>y)&1
        if (1-x[0]) | (x[1]&g): Tf|=1<<m
    fs=size(n,Tf)
    flag='' if fs==gs+3 else '  <-- MISMATCH'
    print(f'k={k} g={Tg} size(g)={gs} size(f)={fs}{flag}',flush=True)
