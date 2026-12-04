import sys
for T in map(int, sys.argv[1:]):
    n=6; ones=bin(T).count('1')
    ess=[i for i in range(n) if any(((T>>k)&1)!=((T>>(k^(1<<i)))&1) for k in range(64))]
    # symmetric pairs
    sym=[]
    for i in range(n):
        for j in range(i+1,n):
            def sw(k):
                bi=(k>>i)&1; bj=(k>>j)&1
                k2=k&~(1<<i)&~(1<<j)|(bj<<i)|(bi<<j); return k2
            if all(((T>>k)&1)==((T>>sw(k))&1) for k in range(64)): sym.append((i,j))
    # unate
    un=[]
    for i in range(n):
        pos=all(not(((T>>k)&1) and not ((T>>(k|1<<i))&1)) for k in range(64) if not (k>>i)&1)
        neg=all(not(((T>>(k|1<<i))&1) and not ((T>>k)&1)) for k in range(64) if not (k>>i)&1)
        un.append('+' if pos else '-' if neg else 'b')
    print(T, 'ones',ones,'ess',ess,'sym',sym,'unate',''.join(un))
