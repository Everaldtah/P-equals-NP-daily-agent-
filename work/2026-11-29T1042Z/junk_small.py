# For every graph on n vertices (up to isomorphism), enumerate ALL least fan-in-exactly-2 AND/OR circuits
# (no dead gates, output = last gate) for the edge function, and report whether some least circuit is in
# TopForm (no AND gate below F strictly inside the cone of an AND gate) with a junk AND (AND not below F),
# together with 2|E| - size - 1.
import itertools,sys
n=int(sys.argv[1]); MAXS=int(sys.argv[2])
N=1<<n; FULL=(1<<N)-1
inp=[sum(1<<x for x in range(N) if x>>i&1) for i in range(n)]
pairs=list(itertools.combinations(range(n),2))
def F(E):
    t=0
    for x in range(N):
        if any(x>>a&1 and x>>b&1 for a,b in E): t|=1<<x
    return t
def canon(E):
    best=None
    for p in itertools.permutations(range(n)):
        k=tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in E))
        if best is None or k<best: best=k
    return best
graphs=set()
for m in range(1,len(pairs)+1):
    for E in itertools.combinations(pairs,m): graphs.add(canon(E))
def search(f,S):
    res=[]
    # gates: (op,a,b) a<=b wires; wires 0..n-1 inputs
    vals=list(inp); gates=[]; used=[0]*(n+S)
    def rec():
        k=len(gates)
        if k==S:
            if vals[-1]==f and all(used[n+j] for j in range(S-1)): res.append(list(gates))
            return
        # prune: unused gates must be consumed: each remaining gate can consume at most 2
        unused=sum(1 for j in range(k) if not used[n+j])
        if unused-1>2*(S-k)-1+ (1 if k<S else 0) : return
        w=n+k
        for a in range(w):
            for b in range(a,w):
                for op in (0,1):
                    v=(vals[a]&vals[b]) if op==0 else (vals[a]|vals[b])
                    if v in vals: continue  # duplicate wire value: not least
                    if op==0 and v&~f and False: pass
                    gates.append((op,a,b)); vals.append(v); used[a]+=1; used[b]+=1
                    rec()
                    gates.pop(); vals.pop(); used[a]-=1; used[b]-=1
    rec(); return res
def analyse(C,f):
    vals=list(inp)
    for op,a,b in C: vals.append((vals[a]&vals[b]) if op==0 else (vals[a]|vals[b]))
    S=len(C)
    def cone(j):  # gates strictly inside cone of gate j
        st=[C[j][1],C[j][2]]; seen=set()
        while st:
            w=st.pop()
            if w>=n and w-n not in seen: seen.add(w-n); st+= [C[w-n][1],C[w-n][2]]
        return seen
    below=[vals[n+j]&~f==0 for j in range(S)]
    ands=[j for j in range(S) if C[j][0]==0]
    top=all(not(below[i]) for j in ands for i in cone(j) if C[i][0]==0)
    junk=[j for j in ands if not below[j]]
    return top,junk
for E in sorted(graphs,key=len):
    f=F(E)
    for S in range(1,MAXS+1):
        r=search(f,S)
        if r:
            tj=[C for C in r if (lambda t:t[0] and t[1])(analyse(C,f))]
            print(len(E),E,"least",S,"#least",len(r),"topform+junk",len(tj),"2E-S-1",2*len(E)-S-1, (tj[0] if tj else ""),flush=True)
            break
    else: print(len(E),E,"none <=",MAXS,flush=True)
