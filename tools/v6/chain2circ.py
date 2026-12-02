# chain2circ.py chain.pkl T : turn a live chain from vnrange.py into a gate list "op a b;..." (NN env = side)
import sys,pickle,os
from vngen import consts
NN=int(os.environ.get('NN','6'))
p=pickle.load(open(sys.argv[1],'rb')); T=int(sys.argv[2])
P,rows,bn=consts(T); M60,_,M2,NGOAL=bn[:4]
def enc(bits): return sum(b<<i for i,b in enumerate(bits))
wire={}
for i in range(2*NN):
    x=enc([int(r[0]==i) if i<NN else int(r[1]==i-NN) for r in rows])
    wire.setdefault(x,i)
gates=[]; nxt=2*NN
def add(op,args,z):
    global nxt
    gates.append((op,args)); wire[z]=nxt; nxt+=1
for s,t in zip(p,p[1:]):
    new=[z for z in t if z not in s]
    if t==[M60] and len(s)<=2 and M60 not in s:
        if len(s)==1: add('not',[wire[s[0]]],M60); continue
        a,b=s
        add('and' if a&b==M60 else 'or',[wire[a],wire[b]],M60); continue
    if not new: continue
    z=new[0]; done=False
    for a in s:
        if M2^a==z: add('not',[wire[a]],z); done=True; break
        for b in s:
            if a!=b and (a&b)==z: add('and',[wire[a],wire[b]],z); done=True; break
            if a!=b and (a|b)==z: add('or',[wire[a],wire[b]],z); done=True; break
        if done: break
    assert done
# output must be the last gate
assert wire[M60]==nxt-1, 'goal not last'
# check on all promise points
def ev(u,v):
    w=[int(i==u) for i in range(NN)]+[int(j==v) for j in range(NN)]
    for op,a in gates:
        if op=='and': w.append(w[a[0]]&w[a[1]])
        elif op=='or': w.append(w[a[0]]|w[a[1]])
        else: w.append(1-w[a[0]])
    return w[-1]
ok=all(ev(u,v)==(T>>(NN*u+v))&1 for u in range(NN) for v in range(NN))
print('gates',len(gates),'nots',sum(op=='not' for op,a in gates),'ok',ok)
print(';'.join(op+' '+' '.join(map(str,a)) for op,a in gates))
