T=[2290649224, 4008636142, 4278190080, 4294967040, 4042321920, 4294967280, 4026531840, 4293980160, 4008636128, 4294967294, 2290122752, 4294506632, 2147483648, 4169170944, 4008241280, 4294901480, 3900735488, 4276676736, 4278118632]
inp=[sum(1<<x for x in range(32) if x>>i&1) for i in range(5)]
W=inp+T
def ways(t,pool):
    r=[]
    for i,a in enumerate(pool):
        for b in pool[i:]:
            if a&b==t: r.append(('and',a,b))
            if a|b==t: r.append(('or',a,b))
    return r
bad=[t for t in T if not ways(t,[w for w in W if w!=t])]
print("not from inputs+targets:",len(bad),bad)
def closes(S):
    avail=list(inp); rest=set(S); prog=[]
    ch=True
    while rest and ch:
        ch=False
        for t in list(rest):
            av=set(avail)
            for a in avail:
                if (t in [a&b for b in avail]) or (t in [a|b for b in avail]):
                    pass
            w=None
            for i,a in enumerate(avail):
                for b in avail[i:]:
                    if a&b==t: w=('and',avail.index(a),avail.index(b));break
                    if a|b==t: w=('or',avail.index(a),avail.index(b));break
                if w: break
            if w:
                avail.append(t); rest.discard(t); prog.append(w); ch=True
    return (not rest), prog, avail
ok,_,_=closes(T); print("targets alone close:",ok)
c1=set()
for i,a in enumerate(W):
    for b in W[i:]:
        c1.add(a&b); c1.add(a|b)
c1-=set(W)
print("cand e1",len(c1))
found=None
for e1 in c1:
    ok,p,av=closes(T+[e1])
    if ok: found=(e1,);break
print("one extra:",found)
if not found:
  cnt=0
  for e1 in c1:
    W2=W+[e1]
    c2=set()
    for i,a in enumerate(W2):
        for b in W2[i:]:
            c2.add(a&b); c2.add(a|b)
    c2-=set(W2)
    for e2 in c2:
        ok,p,av=closes(T+[e1,e2])
        if ok: found=(e1,e2);print("FOUND",found,p,av);break
    if found:break
  print("two extras:",found)
