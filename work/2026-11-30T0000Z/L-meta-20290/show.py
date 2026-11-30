import sys,ast
n=m=8
G=ast.literal_eval(sys.argv[1]); N=16
S={i:(('x%d'%i) if i<8 else ('y%d'%(i-8))) for i in range(N)}
sets={i:{i} for i in range(N)}
for k,(o,a,b) in enumerate(G):
    w=N+k
    if o=='or' and a in sets and b in sets: sets[w]=sets[a]|sets[b]; S[w]='{'+' '.join(S[i] for i in sorted(sets[w]))+'}'
    else: S[w]='g%d'%w
    print(w,o,S[a],S[b],'=',S[w] if w in sets else '')
