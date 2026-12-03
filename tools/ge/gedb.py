#!/usr/bin/env python3
# gedb.py T : gate-elimination bound for a 6-input table where leaves may also be merged lower-bound theorems
# (tools/ge/leafdb.json, matched up to input permutation) at any arity, and 4-input exact leaves capped at 7 (LRAT).
import sys, os, json, functools, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from gelib import restrict, const, exact
CAP4 = int(os.environ.get('CAP4', '7'))
def perm_table(n, T, p):
    R = 0
    for x in range(1 << n):
        y = 0
        for i in range(n):
            if (x >> i) & 1: y |= 1 << p[i]
        if (T >> y) & 1: R |= 1 << x
    return R
PERMS = {n: list(itertools.permutations(range(n))) for n in range(1, 7)}
@functools.lru_cache(None)
def canon(n, T): return min(perm_table(n, T, p) for p in PERMS[n])
db = json.load(open(os.path.join(HERE, 'leafdb.json')))
DB = {}
for k, v in db.items():
    n, T = map(int, k.split(':'))
    c = (n, canon(n, T))
    if c not in DB or DB[c][0] < v[0]: DB[c] = (v[0], v[1], v[2], v[3], T)
def dbk(n, T):
    r = DB.get((n, canon(n, T)))
    return (r[0], r) if r else (0, None)
@functools.lru_cache(None)
def B(n, T):
    k, r = dbk(n, T)
    best = (k, ('db', r)) if r else (-1, None)
    if n <= 4:
        e = min(exact(n, T), CAP4)
        if e > best[0]: best = (e, ('leaf',))
        return best
    for i in range(n):
        T0 = restrict(n, T, i, 0); T1 = restrict(n, T, i, 1)
        if T0 == T1: continue
        bs = {}
        for c, Tc in ((0, T0), (1, T1)):
            if not const(n - 1, Tc): bs[c] = B(n - 1, Tc)[0]
        for c in bs:
            if 1 + bs[c] > best[0]: best = (1 + bs[c], ('one', i, c))
        if len(bs) == 2 and 2 + min(bs.values()) > best[0]: best = (2 + min(bs.values()), ('two', i))
    return best
def tree(n, T, d=0):
    b, mv = B(n, T)
    print('  ' * d + f'n={n} T={T} b={b} {mv}')
    if mv and mv[0] in ('one', 'two'):
        i = mv[1]
        for c in ((mv[2],) if mv[0] == 'one' else (0, 1)):
            Tc = restrict(n, T, i, c)
            if not const(n - 1, Tc): tree(n - 1, Tc, d + 1)
if __name__ == '__main__':
    T = int(sys.argv[1], 0); n = int(sys.argv[2]) if len(sys.argv) > 2 else 6
    tree(n, T)
