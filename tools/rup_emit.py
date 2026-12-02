# emit_rup.py clauses.txt UNIT bound out.lean : clauses.txt = one learned clause per line, literals like x01 -x20 (pigeon,hole)
import sys,re
src,unit,bound,out=sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[4]
NP,NH=5,4
def code(p,h,s): return 2*(NH*p+h)+(0 if s else 1)
L=[]
for line in open(src):
    line=line.strip()
    if not line or line.startswith('#'): continue
    if line=='EMPTY': L.append([]); continue
    c=[]
    for t in line.replace('v',' ').split():
        s=not t.startswith('-'); t=t.lstrip('-'); p,h=int(t[1]),int(t[2]); c.append((p,h,s))
    L.append(c)
inp=[[(p,h,True) for h in range(NH)] for p in range(NP)]
for h in range(NH):
    for p in range(NP):
        for q in range(p+1,NP): inp.append([(p,h,False),(q,h,False)])
neg=lambda l:(l[0],l[1],not l[2])
steps=[]; db=list(inp)
for c in L:
    fs=list(c); trail=[]
    while True:
        prog=False; done=False
        for i,d in enumerate(db):
            rest=[l for l in d if l not in fs]
            if not rest: trail.append(i); done=True; break
            if len(rest)==1 and neg(rest[0]) not in fs:
                trail.append(i); fs.append(neg(rest[0])); prog=True; break
        if done: break
        if not prog: sys.exit('NOT RUP: %s'%c)
    steps.append(([code(*l) for l in c],trail)); db.append(c)
assert L[-1]==[]
import os
t=open(sys.argv[5] if len(sys.argv)>5 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'rup_tmpl_115672.lean')).read()
st='    '+',\n    '.join('(%s, %s)'%(str(a),str(b)) for a,b in steps)
t=re.sub(r'  \(\[\n.*?\n  \] : List', '  ([\n'+st+'\n  ] : List', t, flags=re.S)
t=t.replace('L_meta_115672','L_meta_%s'%unit)
t=t.replace('(learned steps []).length = 15','(learned steps []).length = %d'%len(L))
t=t.replace('ρ.length ≤ 15 :=','ρ.length ≤ %d :='%bound)
open(out,'w').write(t); print('wrote',out,len(L),'clauses; trail lengths',[len(b) for a,b in steps])
