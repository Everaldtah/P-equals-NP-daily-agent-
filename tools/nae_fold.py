# nae_fold.py UNIT : for "NAE list has a fold of at most k clauses" units. Reads Cl from .pnp/UNIT.json, checks
# NAE-unsat, minimality, and whether any single-variable bipartition keeps it unsat (if Cl is minimal and none does,
# no cut with more variables is unsat: the statement is false).
import json, re, sys
from pysat.solvers import Solver
g = json.load(open('/home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs/.pnp/%s.json' % sys.argv[1]))['gap']['statement']
Cl = json.loads(re.search(r'Cl = (\[\[.*?\]\])', g).group(1))
def sat(F):
    s = Solver(name='g4')
    for c in F:
        l = [(v + 1) * (-1 if sg else 1) for v, sg in c]; s.add_clause(l); s.add_clause([-x for x in l])
    r = s.solve(); s.delete(); return r
F0 = [[(l // 2, l % 2) for l in c] for c in Cl]; V = sorted({v for c in F0 for v, _ in c}); nv = max(V) + 1
print('clauses', len(F0), 'vars', len(V), 'unsat', not sat(F0))
keep = [i for i in range(len(F0)) if not sat(F0[:i] + F0[i+1:])]
print('clauses whose removal keeps it unsat:', keep)
tot = 0
for v in V:
    occ = [(i, p) for i in range(len(F0)) for p in range(3) if F0[i][p][0] == v]
    for mask in range(1, 2 ** (len(occ) - 1)):
        G = [list(c) for c in F0]
        for k, (i, p) in enumerate(occ):
            if mask >> k & 1: G[i][p] = (nv, G[i][p][1])
        if not sat(G): tot += 1; print('unsat bipartition', v, mask)
print('unsat bipartitions', tot)
