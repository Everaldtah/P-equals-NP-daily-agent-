#!/usr/bin/env python3
"""SAT search for "eight-input vertex cover and two marked parity outputs" units (L-meta-4269x family).
Usage: python3 vcpar_sat.py <graph mask> <a> <b> <c> <S>
Inputs: wires 0..7 = x0..x7, wire 8 = constant false, wire 9 = constant true (as in the Lean statement:
inputs = bits ++ [false, true]). Gates AND/OR (2 inputs) and NOT (reads its first input), fan-in two,
reading earlier wires. Output = last gate = vertex cover predicate on all 256 inputs. Two wires p, q
(any wire, inputs included) equal x_a xor x_b and x_b xor x_c on every input that is a cover.
Graph: edge i<j present iff bit j*(j-1)/2+i of mask. Env SOLVER (default cadical153), SYM=1.
Prints SAT [(op,a,b),...] p q, then 'verified True'.
"""
import sys, os, itertools
from pysat.solvers import Solver
from pysat.card import CardEnc
G, a, b, c, S = map(int, sys.argv[1:6])
edges = [(i, j) for j in range(8) for i in range(j) if (G >> (j * (j - 1) // 2 + i)) & 1]
N = 10
pts = list(range(256))
def inval(w, x):
    if w < 8: return (x >> w) & 1
    return 0 if w == 8 else 1
cover = [int(all(((x >> i) & 1) or ((x >> j) & 1) for i, j in edges)) for x in pts]
cnt = [0]
def nv():
    cnt[0] += 1; return cnt[0]
cl = []
val = {}
for g in range(S):
    for x in pts: val[N + g, x] = nv()
A = {}; B = {}; OP = {}
for g in range(S):
    w = N + g
    A[g] = [nv() for _ in range(w)]; B[g] = [nv() for _ in range(w)]; OP[g] = [nv(), nv(), nv()]
    for sel in (A[g], B[g], OP[g]):
        enc = CardEnc.equals(lits=sel, bound=1, top_id=cnt[0]); cnt[0] = max(cnt[0], enc.nv); cl += enc.clauses
    for i in range(w):
        for j in range(i): cl.append([-A[g][i], -B[g][j]])     # a <= b
        cl.append([-OP[g][2], -A[g][i], B[g][i]])              # not: b = a
    av = {x: nv() for x in pts}; bv = {x: nv() for x in pts}
    for x in pts:
        for i in range(w):
            for sel, t in ((A[g], av[x]), (B[g], bv[x])):
                if i < N:
                    cl.append([-sel[i], t if inval(i, x) else -t])
                else:
                    cl.append([-sel[i], -val[i, x], t]); cl.append([-sel[i], val[i, x], -t])
        o = val[w, x]; aa = av[x]; bb = bv[x]
        cl += [[-OP[g][0], -o, aa], [-OP[g][0], -o, bb], [-OP[g][0], o, -aa, -bb]]
        cl += [[-OP[g][1], o, -aa], [-OP[g][1], o, -bb], [-OP[g][1], -o, aa, bb]]
        cl += [[-OP[g][2], o, aa], [-OP[g][2], -o, -aa]]
out = N + S - 1
for x in pts: cl.append([val[out, x] if cover[x] else -val[out, x]])
# p, q selectors
PS = [nv() for _ in range(N + S)]; QS = [nv() for _ in range(N + S)]
for sel in (PS, QS):
    enc = CardEnc.equals(lits=sel, bound=1, top_id=cnt[0]); cnt[0] = max(cnt[0], enc.nv); cl += enc.clauses
for sel, (u, v) in ((PS, (a, b)), (QS, (b, c))):
    for w in range(N + S):
        for x in pts:
            if not cover[x]: continue
            t = ((x >> u) & 1) ^ ((x >> v) & 1)
            if w < N:
                if inval(w, x) != t: cl.append([-sel[w]])
            else:
                cl.append([-sel[w], val[w, x] if t else -val[w, x]])
if os.environ.get('SYM'):
    for g in range(S - 2):
        w = N + g
        for i in range(w):
            for j in range(i):
                cl.append([-A[g][i], -A[g + 1][j], A[g + 1][w], B[g + 1][w]])
print('vars', cnt[0], 'clauses', len(cl), 'edges', edges, flush=True)
s = Solver(name=os.environ.get('SOLVER', 'cadical153'), bootstrap_with=cl)
if s.solve():
    Mo = set(x for x in s.get_model() if x > 0)
    res = []
    for g in range(S):
        aa = [i for i, x in enumerate(A[g]) if x in Mo][0]; bb = [i for i, x in enumerate(B[g]) if x in Mo][0]
        o = ['and', 'or', 'not'][[k for k, x in enumerate(OP[g]) if x in Mo][0]]
        res.append((o, aa, bb))
    p = [w for w, x in enumerate(PS) if x in Mo][0]; q = [w for w, x in enumerate(QS) if x in Mo][0]
    print('SAT', res, p, q)
    ok = True
    for x in pts:
        wv = [inval(k, x) for k in range(N)]
        for o, i, j in res:
            wv.append(wv[i] & wv[j] if o == 'and' else wv[i] | wv[j] if o == 'or' else 1 - wv[i])
        ok &= wv[-1] == cover[x]
        if cover[x]:
            ok &= wv[p] == ((x >> a) & 1) ^ ((x >> b) & 1)
            ok &= wv[q] == ((x >> b) & 1) ^ ((x >> c) & 1)
    print('verified', ok)
else:
    print('UNSAT')
