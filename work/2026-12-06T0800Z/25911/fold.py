import random, sys, json
from pysat.solvers import Solver
Cl = [[0, 2, 4], [6, 8, 10], [12, 14, 16], [18, 20, 22], [18, 24, 26], [18, 28, 8], [30, 20, 26], [32, 34, 36], [22, 38, 34], [30, 0, 8], [32, 4, 6], [32, 40, 24], [22, 26, 4], [30, 6, 14], [22, 8, 16], [34, 4, 24], [42, 44, 4], [34, 46, 0], [20, 36, 14], [42, 26, 16], [24, 0, 48], [24, 12, 22], [38, 14, 32], [2, 8, 46], [2, 14, 50], [40, 46, 18], [28, 36, 44], [40, 10, 30], [46, 50, 30], [44, 8, 50], [46, 10, 36], [44, 48, 34], [44, 14, 10], [26, 8, 34], [36, 52, 8], [52, 12, 2], [48, 14, 4]]
def sat(F):  # F: list of clauses of (var, sign) ; NAE
    s = Solver(name='g4')
    for c in F:
        lits = [(v + 1) * (-1 if sg else 1) for v, sg in c]
        s.add_clause(lits); s.add_clause([-x for x in lits])
    r = s.solve(); s.delete(); return r
F0 = [[(l // 2, l % 2) for l in c] for c in Cl]
print('Cl sat?', sat(F0), 'vars', len({v for c in F0 for v, _ in c}))
crit = [i for i in range(len(F0)) if not sat(F0[:i] + F0[i+1:])]
print('critical clauses', len(crit))
def mus(F, order):
    S = [F[i] for i in order]
    i = 0
    while i < len(S):
        T = S[:i] + S[i+1:]
        if not sat(T): S = T
        else: i += 1
    return S
best = None
random.seed(1)
for t in range(300):
    o = list(range(len(F0))); random.shuffle(o)
    S = mus(F0, o); k = len(S); v = len({x for c in S for x, _ in c})
    if best is None or k < best[0]: best = (k, v, S); print(t, 'MUS', k, 'clauses', v, 'vars', flush=True)
json.dump(best[2], open('mus.json', 'w'))
