import itertools, subprocess, sys
def tt(n,E): return sum(1<<x for x in range(1<<n) if any((x>>a)&1 and (x>>b)&1 for a,b in E))
def vc(n,E):
    for k in range(n+1):
        if any(all(a in S or b in S for a,b in E) for S in itertools.combinations(range(n),k)): return k
G={'C5':(5,[(0,1),(1,2),(2,3),(3,4),(4,0)]),'P5':(5,[(0,1),(1,2),(2,3),(3,4)]),'C6':(6,[(i,(i+1)%6) for i in range(6)]),
   'C5+pend':(6,[(0,1),(1,2),(2,3),(3,4),(4,0),(0,5)]), 'bull-free tri+2':(5,[(0,1),(1,2),(0,2),(2,3),(3,4)])}
for name,(n,E) in G.items():
    star=len(E)+vc(n,E)-1
    r=subprocess.run(['timeout','300','python3','../../../tools/ge/synth.py',str(n),str(tt(n,E)),str(star-1)],capture_output=True,text=True)
    print(name,'E',len(E),'vc',vc(n,E),'star',star,'S=star-1:',r.stdout.strip().split('\n')[-1][:150],flush=True)
