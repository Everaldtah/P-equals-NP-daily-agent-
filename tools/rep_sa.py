#!/usr/bin/env python3
"""Simulated annealing for small promise circuits (rep units: one row + one column active).
Usage: python3 rep_sa.py <n> <m> <mask> <S> [seconds] [seed]
  env MONO=1 (AND/OR only; default AND/OR/NOT), DROPWIRE=k (points with input k on are don't-care).
Table bit m*i+j of mask = value on (row i, column j). Inputs: rows 0..n-1, columns n..n+m-1.
Each wire is a bitmask over the n*m points. The output is the last gate. On success prints
SAT [(op,a,b),...] in the format of promise_sat.py (rows/cols numbering identical) and 'verified True'.
"""
import sys, os, random, math, time
n, m, M, S = map(int, sys.argv[1:5])
T = float(sys.argv[5]) if len(sys.argv) > 5 else 600
seed = int(sys.argv[6]) if len(sys.argv) > 6 else int(time.time() * 1000) % 100000
rnd = random.Random(seed)
MONO = os.environ.get('MONO', '0') not in ('', '0')
DROP = os.environ.get('DROPWIRE')
N = n + m
P = n * m
FULL = (1 << P) - 1
inp = []
for i in range(n):
    inp.append(sum(1 << (i * m + j) for j in range(m)))
for j in range(m):
    inp.append(sum(1 << (i * m + j) for i in range(n)))
target = sum(1 << (i * m + j) for i in range(n) for j in range(m) if (M >> (m * i + j)) & 1)
care = FULL
if DROP is not None:
    care &= ~inp[int(DROP)]
OPS = ['and', 'or'] if MONO else ['and', 'or', 'not']


def evalc(g):
    w = list(inp)
    for o, a, b in g:
        if o == 'and': w.append(w[a] & w[b])
        elif o == 'or': w.append(w[a] | w[b])
        else: w.append(FULL ^ w[a])
    return w


def cost(g):
    w = evalc(g)
    return min(bin((x ^ target) & care).count('1') for x in w[N:])


def trim(g):
    w = evalc(g)
    k = min(range(S), key=lambda k: bin((w[N + k] ^ target) & care).count('1'))
    return g[:k + 1]


def rgate(k):
    o = rnd.choice(OPS)
    a = rnd.randrange(N + k); b = rnd.randrange(N + k)
    return (o, a, b)


best_all = None
t0 = time.time()
while time.time() - t0 < T:
    g = [rgate(k) for k in range(S)]
    c = cost(g)
    temp = float(os.environ.get('TEMP', '1.0'))
    it = 0
    while time.time() - t0 < T and it < 400000:
        it += 1
        k = rnd.randrange(S)
        old = g[k]
        r = rnd.random()
        if r < 0.2:
            g[k] = (rnd.choice(OPS), old[1], old[2])
        elif r < 0.6:
            g[k] = (old[0], rnd.randrange(N + k), old[2])
        else:
            g[k] = (old[0], old[1], rnd.randrange(N + k))
        c2 = cost(g)
        if c2 <= c or rnd.random() < math.exp((c - c2) / temp):
            c = c2
        else:
            g[k] = old
        temp = max(0.3, temp * 0.99999)
        if c == 0:
            g = trim(g)
            print('SAT', g)
            w = evalc(g)
            print('verified', ((w[-1] ^ target) & care) == 0)
            print('seed', seed, 'time', round(time.time() - t0, 1))
            sys.exit(0)
    if best_all is None or c < best_all: best_all = c
print('NOTFOUND best', best_all)
