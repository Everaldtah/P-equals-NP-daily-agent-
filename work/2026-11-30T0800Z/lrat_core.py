# usage: lrat_core.py f.lrat  -> number of steps and hints in the core (additions the empty clause depends on)
import sys
deps={}; last=None
with open(sys.argv[1]) as fh:
    for line in fh:
        p=line.split()
        if len(p)>1 and p[1]=='d': continue
        cid=int(p[0]); z=p.index('0',1)
        lits=p[1:z]; hints=[int(h) for h in p[z+1:-1]]
        deps[cid]=hints
        if not lits: last=cid
need=set(); st=[last]; nh=0
while st:
    c=st.pop()
    if c in need or c not in deps: continue
    need.add(c); nh+=len(deps[c]); st.extend(deps[c])
print("steps",len(deps),"core steps",len(need),"core hints",nh)
