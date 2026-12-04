#!/usr/bin/env python3
# Exact synthesis: fan-in-2 AND/OR/NOT circuit with exactly S gates for an n-input table T (output = last gate),
# symmetry broken: every gate used, NOT never reads a NOT, no gate reads the same wire twice, adjacent independent
# gates in increasing choice order. Prints "SAT and a b;or a b;not a;..." (gefile.py format) or UNSAT.
# env FIXED="op a b;...": kept prefix gates (free wires n..); S counts new gates only (wire numbers continue after them).
# Usage: python3 synth.py n T S [solver]   (env DEPTH=d bounds the output depth; FAN1, KISSAT)
import sys
from pysat.solvers import Solver
n = int(sys.argv[1]); T = int(sys.argv[2], 0); S = int(sys.argv[3]); SOLV = sys.argv[4] if len(sys.argv) > 4 else 'cadical153'
P = 1 << n
import os as _os
_wv = [sum(1 << k for k in range(P) if (k >> i) & 1) for i in range(n)]
for _g in [x.split() for x in _os.environ.get('FIXED', '').split(';') if x.strip()]:
    _a = _wv[int(_g[1])]
    _wv.append(((1 << P) - 1) & ~_a if _g[0] == 'not' else (_a & _wv[int(_g[2])] if _g[0] == 'and' else _a | _wv[int(_g[2])]))
n0 = n; n = len(_wv)
cnt = [0]
def nv(): cnt[0] += 1; return cnt[0]
cl = []
val = {(n + g, k): nv() for g in range(S) for k in range(P)}
def V(w, k): return bool((_wv[w] >> k) & 1) if w < n else val[w, k]
choices = {}; sel = {}
for g in range(S):
    w = n + g; ch = []
    for a in range(w):
        for b in range(a + 1, w):
            ch += [('and', a, b), ('or', a, b)]
        ch.append(('not', a, a))
    choices[g] = ch
    for c in ch: sel[g, c] = nv()
    lits = [sel[g, c] for c in ch]
    cl.append(lits)
    for i in range(len(lits)):
        for j in range(i): cl.append([-lits[i], -lits[j]])
    for c in ch:
        s = sel[g, c]; op, a, b = c
        for k in range(P):
            o = val[w, k]; va = V(a, k); vb = V(b, k)
            for x in (0, 1):
                if isinstance(va, bool) and va != bool(x): continue
                for y in (0, 1):
                    if isinstance(vb, bool) and vb != bool(y): continue
                    if op == 'not' and x != y: continue
                    r = (x & y) if op == 'and' else (x | y) if op == 'or' else 1 - x
                    cc = [-s]
                    if not isinstance(va, bool): cc.append(-va if x else va)
                    if op != 'not' and not isinstance(vb, bool): cc.append(-vb if y else vb)
                    cc.append(o if r else -o); cl.append(cc)
isnot = {g: nv() for g in range(S)}
for g in range(S):
    nots = [sel[g, c] for c in choices[g] if c[0] == 'not']
    cl.append([-isnot[g]] + nots)
    for s in nots: cl.append([isnot[g], -s])
# NOT never reads a NOT gate
for g in range(S):
    for c in choices[g]:
        if c[0] == 'not' and c[1] >= n: cl.append([-sel[g, c], -isnot[c[1] - n]])
# every non-output gate is read by a later gate
for g in range(S - 1):
    w = n + g
    cl.append([sel[h, c] for h in range(g + 1, S) for c in choices[h] if w in (c[1], c[2])])
# FAN1="i:op,..." (sound when the restriction x_i := c needs >= S-1 gates; op = and for c=1, or for c=0):
# input i is read by exactly one gate, and that gate is an op gate.
import os
for item in [x for x in os.environ.get('FAN1', '').split(',') if x]:
    i, op = item.split(':'); i = int(i)
    reads = []
    for g in range(S):
        for c in choices[g]:
            if i in (c[1], c[2]):
                if c[0] != op: cl.append([-sel[g, c]])
                else: reads.append(sel[g, c])
    cl.append(reads)
    for a in range(len(reads)):
        for b in range(a): cl.append([-reads[a], -reads[b]])
# DEPTH=d: the output (last gate) has depth <= d (inputs depth 0, each gate one more than its deepest operand).
if os.environ.get('DEPTH'):
    D = int(os.environ['DEPTH'])
    ge = {(n + g, t): nv() for g in range(S) for t in range(2, D + 2)}  # ge[w,t]: depth(w) >= t (t >= 2; every gate >= 1)
    for g in range(S):
        for c in choices[g]:
            for a in set((c[1], c[2])):
                if a < n: continue
                for t in range(2, D + 1):  # depth(a) >= t -> depth(g) >= t+1
                    cl.append([-sel[g, c], -ge[a, t], ge[n + g, t + 1]])
                cl.append([-sel[g, c], ge[n + g, 2]])  # reads a gate -> depth >= 2
    cl.append([-ge[n + S - 1, D + 1]])
# output
for k in range(P): cl.append([val[n + S - 1, k]] if (T >> k) & 1 else [-val[n + S - 1, k]])
# no two gates compute the same: skip (costly). adjacent independent gates ordered
for g in range(S - 1):
    w = n + g; idx = {c: i for i, c in enumerate(choices[g])}
    for c2 in choices[g + 1]:
        if w in (c2[1], c2[2]): continue
        i2 = idx[c2]
        for c in choices[g][i2 + 1:]:
            cl.append([-sel[g, c], -sel[g + 1, c2]])
KIS = os.environ.get('KISSAT')  # path of a kissat binary: solve the DIMACS with it instead of pysat
if KIS:
    import subprocess, tempfile
    fn = os.path.abspath(f'synth_{n}_{T}_{S}_{os.getpid()}.cnf')
    with open(fn, 'w') as f:
        f.write(f'p cnf {cnt[0]} {len(cl)}\n')
        for c in cl: f.write(' '.join(map(str, c)) + ' 0\n')
    r = subprocess.run([KIS, '-q', fn] + os.environ.get('KISSAT_OPTS', '').split(), capture_output=True, text=True)
    os.remove(fn)
    if r.returncode == 10:
        m = set(int(x) for l in r.stdout.split('\n') if l.startswith('v') for x in l.split()[1:] if int(x) > 0)
        res = []
        for g in range(S):
            c = next(c for c in choices[g] if sel[g, c] in m)
            res.append(f'not {c[1]}' if c[0] == 'not' else f'{c[0]} {c[1]} {c[2]}')
        print('SAT ' + ';'.join(res))
    elif r.returncode == 20: print('UNSAT')
    else: print('UNKNOWN', r.returncode)
    sys.exit(0)
with Solver(name=SOLV, bootstrap_with=cl) as sv:
    if sv.solve():
        m = set(l for l in sv.get_model() if l > 0)
        res = []
        for g in range(S):
            c = next(c for c in choices[g] if sel[g, c] in m)
            res.append(f'not {c[1]}' if c[0] == 'not' else f'{c[0]} {c[1]} {c[2]}')
        print('SAT ' + ';'.join(res))
    else:
        print('UNSAT')
