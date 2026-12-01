# For each set Z of e vertices set to 0, compute whether the restricted edge function on the remaining
# vertices needs > S AND-type gates (free NOTs): runs tools/andtype_exact.py at size S (UNSAT = needs >= S+1).
import sys, itertools, subprocess
E=[tuple(map(int,e.split('-'))) for e in sys.argv[1].split(',')]; e=int(sys.argv[2]); S=int(sys.argv[3])
V=sorted({v for ed in E for v in ed})
for Z in itertools.combinations(V,e):
    keep=[v for v in V if v not in Z]; idx={v:i for i,v in enumerate(keep)}
    Es=[(idx[a],idx[b]) for a,b in E if a in idx and b in idx]
    n=len(keep); T=0
    for x in range(1<<n):
        if any((x>>a)&1 and (x>>b)&1 for a,b in Es): T|=1<<x
    r=subprocess.run(['timeout','300','python3','tools/andtype_exact.py',str(n),str(T),str(S)],capture_output=True,text=True).stdout.strip().split('\n')[-1][:60]
    print(Z,'keep',keep,'edges',len(Es),'S=%d'%S,r,flush=True)
