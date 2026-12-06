# min-cost AND/OR DAG of "pigeons Q do not fit into free holes F" clauses for PHP(m, n), via RC2 MaxSAT
import sys, itertools
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2
m, n = int(sys.argv[1]), int(sys.argv[2])
P, H = range(m), range(n)
states = {}
def key(Q, O, S): return (frozenset(Q), frozenset(O), frozenset(S))
# enumerate states reachable from the goal top-down
goal = key(P, [], [])
todo = [goal]; seen = {goal}; methods = {}
def free(s):
    Q, O, S = s; return [h for h in H if h not in O and h not in {hh for _, hh in S}]
while todo:
    s = todo.pop(); Q, O, S = s; F = free(s); ms = []
    for q in sorted(Q):  # (a) pigeon split, uses P(q,S)
        ch = [('P', q, S)] + [key(Q - {q}, O, S | {(q, j)}) for j in F]
        ms.append((len(F), ch, ('a', q)))
    for (p, h) in S:  # (b) conversion
        ch = [key(Q, O | {h}, S - {(p, h)})]
        ms.append((len(Q), ch, ('b', p, h)))
    methods[s] = ms
    for _, ch, _ in ms:
        for c in ch:
            if c not in seen:
                seen.add(c)
                if c[0] == 'P':
                    todo2 = [c]
                    while todo2:
                        t = todo2.pop(); _, q, SS = t
                        methods[t] = [(1, [('P', q, SS - {x})], ('p', x)) for x in SS] if SS else [(0, [], ('ax',))]
                        for _, cc, _ in methods[t]:
                            for c2 in cc:
                                if c2 not in seen: seen.add(c2); todo2.append(c2)
                else: todo.append(c)
print('nodes', len(methods), file=sys.stderr)
ids = {}
def v(x):
    if x not in ids: ids[x] = len(ids) + 1
    return ids[x]
w = WCNF(); w.append([v(('u', goal))])
for s, ms in methods.items():
    mv = []
    for i, (c, ch, tag) in enumerate(ms):
        mvar = v(('m', s, i)); mv.append(mvar)
        for cc in ch: w.append([-mvar, v(('u', cc))])
        if c: w.append([-mvar], weight=c)
    w.append([-v(('u', s))] + mv)
rc = RC2(w, solver='g4', adapt=True, exhaust=True, minz=True)
mod = rc.compute(); print('cost', rc.cost, file=sys.stderr)
ms_ = set(x for x in mod if x > 0)
import pickle
chosen = {s: ms[i] for s, ms in methods.items() for i in range(len(ms)) if v(('m', s, i)) in ms_ and v(('u', s)) in ms_}
pickle.dump((goal, chosen), open(sys.argv[3], 'wb'))
