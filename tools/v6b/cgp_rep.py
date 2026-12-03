#!/usr/bin/env python3
# cgp_rep.py T S [seconds] [seed] [L] (env MAXNOT=k): CGP for 6x6 one-a-side tables (12 inputs r0..r5,c0..c5,
# 36 points, bit 6i+j). Derived from tools/ge/cgp.py: (1+4) CGP with a redundant genome of L nodes (default 3S) and an output gene;
# fitness = (wrong rows, active gates), lexicographic, neutral drift (accept equal). Stops when a correct circuit with
# <= S active gates appears; prints "SAT and a b;..." (exactly the active gates, output = last; gefile/synth format),
# padded never: if fewer than S active gates are found it still prints them (then the value is below S).
# Restarts from scratch every 3M evaluations. Else prints "NOTFOUND best=(errors, active)".
import sys, random, time
import os
T, S = int(sys.argv[1], 0), int(sys.argv[2]); n = 12
secs = float(sys.argv[3]) if len(sys.argv) > 3 else 600
seed = int(sys.argv[4]) if len(sys.argv) > 4 else int(time.time())
L = int(sys.argv[5]) if len(sys.argv) > 5 else 3 * S
MAXNOT = int(os.environ.get('MAXNOT', '99'))
rng = random.Random(seed)
P = 36; FULL = (1 << P) - 1
inp = [sum(1 << (6 * i + j) for j in range(6)) for i in range(6)] + [sum(1 << (6 * i + j) for i in range(6)) for j in range(6)]
def active(gen, out):
    act = set(); st = [out]
    while st:
        w = st.pop()
        if w < n or w in act: continue
        act.add(w); op, a, b = gen[w - n]
        st.append(a)
        if op != 2: st.append(b)
    return act
def fit(gen, out):
    act = active(gen, out)
    v = {}
    for w in sorted(act):
        op, a, b = gen[w - n]
        x = inp[a] if a < n else v[a]
        if op == 2: v[w] = FULL ^ x
        else:
            y = inp[b] if b < n else v[b]
            v[w] = (x & y) if op == 0 else (x | y)
    o = inp[out] if out < n else v[out]
    nn = sum(1 for w in act if gen[w - n][0] == 2)
    return (bin(o ^ T).count('1') + 40 * max(0, nn - MAXNOT), len(act))
def extract(gen, out):
    act = sorted(active(gen, out)); ren = {i: i for i in range(n)}
    res = []
    for j, w in enumerate(act):
        ren[w] = n + j; op, a, b = gen[w - n]
        res.append(f'not {ren[a]}' if op == 2 else f'{"and" if op == 0 else "or"} {ren[a]} {ren[b]}')
    return ';'.join(res)
t0 = time.time(); best_all = (P, 0)
while time.time() - t0 < secs:
    gen = [[rng.randrange(3), rng.randrange(n + g), rng.randrange(n + g)] for g in range(L)]
    out = n + L - 1
    pf = fit(gen, out); evals = 0
    while evals < 3000000 and time.time() - t0 < secs:
        best = None
        for _ in range(4):
            c = [list(g) for g in gen]; co = out
            act = active(c, co)
            # mutate until an active gene changes (Goldman-Punch "single active mutation")
            while True:
                pos = rng.randrange(3 * L + 1)
                if pos == 3 * L:
                    co = rng.randrange(n, n + L); break
                g, j = divmod(pos, 3)
                c[g][j] = rng.randrange(3) if j == 0 else rng.randrange(n + g)
                if n + g in act and not (j == 2 and c[g][0] == 2): break
            f = fit(c, co); evals += 1
            if best is None or f <= best[0]: best = (f, c, co)
        if best[0] <= pf: pf, gen, out = best
        if pf[0] == 0 and pf[1] <= S:
            print('SAT ' + extract(gen, out), flush=True); sys.exit(0)
    best_all = min(best_all, pf)
print(f'NOTFOUND best={best_all}')
