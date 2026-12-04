# window.py T S "gates" [maxtries] : improve a known 6x6 circuit (gate list, wires 12+) to S gates by keeping a
# predecessor-closed subset D of its gates (as free items) and re-synthesising the rest with mn2_sat.py (FIXED=D,
# budget S-|D|, K nodes for K = 1..min(4, S-|D|)). Tries larger D first (fast SATs), random order within a size.
# Prints "SAT gates" (verified by mn2_sat) for the first hit. env: TO (seconds per SAT, default 60), SEED, DMIN.
import sys, os, subprocess, random, itertools
T, S, G = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
maxtries = int(sys.argv[4]) if len(sys.argv) > 4 else 10 ** 9
TO = int(os.environ.get('TO', '60')); rng = random.Random(int(os.environ.get('SEED', '1')))
gs = [g.split() for g in G.split(';') if g.strip()]
n = len(gs)
pred = [set(int(x) - 12 for x in g[1:] if int(x) >= 12) for g in gs]
# enumerate predecessor-closed subsets (downsets) by DFS over gates in order
downs = []
def rec(i, cur):
    if i == n: downs.append(frozenset(cur)); return
    rec(i + 1, cur)
    if pred[i] <= cur: rec(i + 1, cur | {i})
if n <= 20: rec(0, frozenset())
dmin = int(os.environ.get('DMIN', '3'))
downs = [d for d in downs if dmin <= len(d) <= S - 1 and (n - 1) not in d]
bysize = {}
for d in downs: bysize.setdefault(len(d), []).append(d)
order = []
for sz in sorted(bysize, reverse=True):
    l = bysize[sz]; rng.shuffle(l); order += l
print('downsets', len(order), flush=True)
H = os.path.dirname(os.path.abspath(__file__))
tries = 0
for d in order:
    idx = sorted(d); mp = {}
    fixed = []
    for k, i in enumerate(idx):
        g = gs[i]
        ops = [int(x) if int(x) < 12 else mp[int(x)] for x in g[1:]]
        mp[12 + i] = 12 + k
        fixed.append(' '.join([g[0]] + [str(x) for x in ops]))
    budget = S - len(d)
    for K in range(1, min(4, budget) + 1):
        tries += 1
        if tries > maxtries: print('NOTFOUND'); sys.exit(0)
        env = dict(os.environ, FIXED=';'.join(fixed)); env.pop('KISSAT', None)
        try:
            o = subprocess.run(['python3', H + '/mn2_sat.py', str(T), str(budget), str(K)], env=env, capture_output=True,
                               text=True, timeout=TO).stdout
        except subprocess.TimeoutExpired:
            continue
        if 'verified True' in o:
            line = [l for l in o.splitlines() if l.startswith('SAT ')][0]
            print('KEEP', sorted(d), 'K', K, flush=True); print(line, flush=True); sys.exit(0)
print('NOTFOUND')
