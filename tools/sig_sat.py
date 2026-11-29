#!/usr/bin/env python3
"""SAT search for signature circuits: inputs are bit vectors (signatures over P points), gates are
AND/OR of two earlier wires (bitwise), and some gate must equal a target signature.
Usage: python3 sig_sat.py <P> <S> <target> <in0> <in1> ...
  env SOLVER (default cadical153), SYM=1 (adjacent gate ordering), LAST=1 (target must be the last gate),
  NOTSAME=1 (forbid a gate reading the same wire twice).
Prints SAT [(op,a,b),...] target_wire, 'verified True'. Wires: inputs 0..n-1, gate g is wire n+g.
"""
import sys, os
from pysat.solvers import Solver
from pysat.card import CardEnc
P, S, T = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
IN = [int(x) for x in sys.argv[4:]]
n = len(IN)
cnt = [0]
def nv():
    cnt[0] += 1; return cnt[0]
cl = []
val = {}
for g in range(S):
    for p in range(P): val[n + g, p] = nv()
A = {}; B = {}; OP = {}
for g in range(S):
    w = n + g
    A[g] = [nv() for _ in range(w)]; B[g] = [nv() for _ in range(w)]; OP[g] = nv()  # OP true = AND, false = OR
    for sel in (A[g], B[g]):
        enc = CardEnc.equals(lits=sel, bound=1, top_id=cnt[0]); cnt[0] = max(cnt[0], enc.nv); cl += enc.clauses
    for i in range(w):
        for j in range(i if not os.environ.get('NOTSAME') else i + 1):
            pass
        for j in range(i): cl.append([-A[g][i], -B[g][j]])   # a <= b
        if os.environ.get('NOTSAME'): cl.append([-A[g][i], -B[g][i]])
    for p in range(P):
        av = nv(); bv = nv()
        for i in range(w):
            for sel, t in ((A[g], av), (B[g], bv)):
                if i < n:
                    cl.append([-sel[i], t if (IN[i] >> p) & 1 else -t])
                else:
                    cl.append([-sel[i], -val[i, p], t]); cl.append([-sel[i], val[i, p], -t])
        o = val[w, p]
        cl += [[-OP[g], -o, av], [-OP[g], -o, bv], [-OP[g], o, -av, -bv]]
        cl += [[OP[g], o, -av], [OP[g], o, -bv], [OP[g], -o, av, bv]]
TS = [nv() for _ in range(S)]
if os.environ.get('LAST'):
    cl.append([TS[S - 1]])
cl.append(TS)
for g in range(S):
    for p in range(P):
        cl.append([-TS[g], val[n + g, p] if (T >> p) & 1 else -val[n + g, p]])
if os.environ.get('SYM'):
    for g in range(S - 2):
        w = n + g
        for i in range(w):
            for j in range(i):
                cl.append([-A[g][i], -A[g + 1][j], A[g + 1][w], B[g + 1][w]])
print('vars', cnt[0], 'clauses', len(cl), flush=True)
s = Solver(name=os.environ.get('SOLVER', 'cadical153'), bootstrap_with=cl)
if s.solve():
    Mo = set(x for x in s.get_model() if x > 0)
    res = []
    for g in range(S):
        a = [i for i, x in enumerate(A[g]) if x in Mo][0]; b = [i for i, x in enumerate(B[g]) if x in Mo][0]
        res.append(('and' if OP[g] in Mo else 'or', a, b))
    tw = n + [g for g in range(S) if TS[g] in Mo][0]
    w = list(IN)
    for o, a, b in res: w.append(w[a] & w[b] if o == 'and' else w[a] | w[b])
    print('SAT', res, tw)
    print('verified', w[tw] == T)
else:
    print('UNSAT')
