import sys
from pysat.solvers import Solver
k,m=8,22; s,t=0,1
N=[]
for v in range(k*m):
    l=[(v//m)*m+(v%m+1)%m]
    if (v%m)%2==0 and v//m+1<k: l.append(v+m)
    if (v%m)%2==1 and 1<=v//m: l.append(v-m)
    N.append(l)
S=Solver(name='cadical153')
S.add_clause([s+1]); S.add_clause([-(t+1)])
for v in range(k*m):
    S.add_clause([-(v+1)]+[y+1 for y in N[v]]); S.add_clause([v+1]+[-(y+1) for y in N[v]])
print('SAT' if S.solve() else 'UNSAT')
