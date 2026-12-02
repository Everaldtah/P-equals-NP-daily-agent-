# Generator for "Six-by-six table T needs exactly VALUE AND/OR/NOT gates (<=1 NOT)" value units.
import os
NN=int(os.environ.get("NN","6"))
# Template = a merged sibling file (kernel backward search, PEqualNP/Outside/V_meta_124706__k11.lean).
import re,sys
def pairs_for(T):
    tb=lambda p:(T>>(NN*p[0]+p[1]))&1
    pts=[(i,j) for i in range(NN) for j in range(NN)]
    ones=[p for p in pts if tb(p)]; zeros=[p for p in pts if not tb(p)]
    near=[(a,b) for a in ones for b in zeros if a[0]==b[0] or a[1]==b[1]]
    far=[(a,b) for a in ones for b in zeros if not(a[0]==b[0] or a[1]==b[1])]
    return near+far
def enc(bits): return sum(b<<i for i,b in enumerate(bits))
def consts(T,pr=None):
    pr=pr if pr is not None else pairs_for(T); P=len(pr)
    rows=[a for a,b in pr]+[b for a,b in pr]
    def inp(i):  # wire i: 0-5 row u, 6-11 col v
        return [int(p[0]==i) if i<NN else int(p[1]==i-NN) for p in rows]
    M2=(1<<2*P)-1
    inps=[]
    for i in range(2*NN):
        x=enc(inp(i))
        if x not in (0,M2) and x not in inps: inps.append(x)
    M60=(1<<P)-1
    return P,rows,[M60,1<<P,M2,M2^M60]+inps
def bignat(name,x):
    ch=[]
    while True:
        ch.append(x&0xffffffffffffffff); x>>=64
        if x==0: break
    ch=ch[::-1]
    e='0x%x'%ch[0]
    for c in ch[1:]: e='Nat.lor (Nat.shiftLeft (%s) 64) 0x%x'%(e,c)
    return 'def %s : Nat := %s'%(name,e)
if __name__=='__main__':
    T=int(sys.argv[1])
    P,rows,bn=consts(T)
    for i,x in enumerate(bn): print(bignat('bigNat_%d'%i,x))
