# sweep.py n : for every n x n table (up to row/col perms, transpose) find least general (AND/OR/NOT) and least AND/OR size
import itertools,subprocess,sys,os
n=int(sys.argv[1]); PS='/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/tools/promise_sat.py'
def canon(M):
    best=None
    for t in (0,1):
        for rp in itertools.permutations(range(n)):
            for cp in itertools.permutations(range(n)):
                v=0
                for u in range(n):
                    for w in range(n):
                        a,b=(rp[u],cp[w])
                        bit=(M>>(n*a+b))&1 if not t else (M>>(n*b+a))&1
                        v|=bit<<(n*u+w)
                if best is None or v<best: best=v
    return best
seen=set()
for M in range(1<<(n*n)):
    c=canon(M)
    if c in seen: continue
    seen.add(c)
def least(M,mono,lo=1,hi=20):
    for S in range(lo,hi):
        env=dict(os.environ,MONO='1' if mono else '0',SYM='1')
        o=subprocess.run(['python3',PS,'rep',str(n),str(n),str(M),str(S)],env=env,capture_output=True,text=True).stdout
        if 'SAT [' in o: return S,o.split('SAT ')[1].split('\n')[0]
    return None,None
for M in sorted(seen):
    if M==0 or M==(1<<(n*n))-1: continue
    if all(((M>>(n*u+w))&1)==((M>>(n*u))&1) for u in range(n) for w in range(n)): pass
    g,cg=least(M,False); m,cm=least(M,True,g)
    print(M,g,m,m-g,cg,flush=True)
