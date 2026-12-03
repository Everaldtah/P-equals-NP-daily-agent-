import itertools
T=8824856729481650176
f=lambda x:(T>>x)&1
ops={'and':lambda a,b:a&b,'or':lambda a,b:a|b,'xor':lambda a,b:a^b,'andn':lambda a,b:a&(1-b),'nand':lambda a,b:a&b^1}
# test for simple disjoint decomposition f = F(g(xi,xj), rest)
for i,j in itertools.combinations(range(6),2):
  for name,op in [('and',lambda a,b:a&b),('or',lambda a,b:a|b),('xor',lambda a,b:a^b),('a&~b',lambda a,b:a&(1-b)),('~a&b',lambda a,b:(1-a)&b)]:
    ok=True;tab={}
    for x in range(64):
      a=(x>>i)&1;b=(x>>j)&1;g=op(a,b);rest=x&~(1<<i)&~(1<<j)
      k=(rest,g)
      if k in tab and tab[k]!=f(x): ok=False;break
      tab[k]=f(x)
    if ok: print('decomp',i,j,name)
print(bin(T).count('1'))
