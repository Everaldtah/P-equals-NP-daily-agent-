import itertools
E=[(0,1),(0,4),(1,8),(2,5),(2,6),(3,8),(3,9),(4,5),(4,7),(5,8),(6,7),(6,9),(7,9),(8,9)]
for k in range(1,11):
    for S in itertools.combinations(range(10),k):
        if all(a in S or b in S for a,b in E): print(k,S); break
    else: continue
    break
