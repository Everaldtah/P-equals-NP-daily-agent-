# pick 12 true + 12 false points of the restricted function (vars keep, others 0) so that <= S AND-type gates
# cannot compute it on those 24 points (andtype_exact with ROWS); random tries, minimal-true / maximal-false first
import sys, random, subprocess, itertools
E=[tuple(map(int,e.split('-'))) for e in sys.argv[1].split(',')]; keep=[int(v) for v in sys.argv[2].split(',')]; S=int(sys.argv[3])
n=len(keep); idx={v:i for i,v in enumerate(keep)}
Es=[(idx[a],idx[b]) for a,b in E if a in idx and b in idx]
f=lambda x: any((x>>a)&1 and (x>>b)&1 for a,b in Es)
T=sum(1<<x for x in range(1<<n) if f(x))
on=[x for x in range(1<<n) if f(x)]; off=[x for x in range(1<<n) if not f(x)]
mins=[x for x in on if not any(y!=x and y&x==y for y in on)]
maxs=[x for x in off if not any(y!=x and y|x==y for y in off)]
print('on',len(on),'off',len(off),'mins',mins,'maxs',maxs,flush=True)
random.seed(int(sys.argv[4]) if len(sys.argv)>4 else 1)
for t in range(int(sys.argv[5]) if len(sys.argv)>5 else 20):
    A=mins+random.sample([x for x in on if x not in mins],12-len(mins)) if len(mins)<=12 else random.sample(mins,12)
    rest=[x for x in off if x not in maxs]
    B=(maxs+random.sample(rest,min(len(rest),12-len(maxs))) if len(maxs)<=12 else random.sample(maxs,12))
    while len(B)<12: B.append(random.choice(off))
    rows=','.join(map(str,A+B))
    r=subprocess.run(['timeout','300','python3','tools/andtype_exact.py',str(n),str(T),str(S)],capture_output=True,text=True,env=dict(__import__('os').environ,ROWS=rows)).stdout.strip().split('\n')[-1][:40]
    print('try',t,'A',A,'B',B,r,flush=True)
    if r.startswith('UNSAT'): break
