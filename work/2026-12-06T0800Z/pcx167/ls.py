# local search over method choices in the state DAG of dag.py; cost = total cost of states reachable from the goal
import sys, random, pickle
sys.argv_saved = sys.argv[:]
m, n, secs, seed = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
random.seed(seed)
src = open('dag.py').read().split("print('nodes'")[0]
sys.argv = ['dag.py', str(m), str(n)]
exec(src)
keys = list(methods)
choice = {s: 0 for s in keys}
# init: K-scheme preference: prefer (b) when available, else (a) with max q
for s in keys:
    ms = methods[s]
    if s[0] == 'P': continue
    b = [i for i, x in enumerate(ms) if x[2][0] == 'b']
    a = [i for i, x in enumerate(ms) if x[2][0] == 'a']
    choice[s] = b[0] if b else a[-1]
def cost():
    seen = set(); st = [goal]; tot = 0
    while st:
        s = st.pop()
        if s in seen: continue
        seen.add(s); c, ch, _ = methods[s][choice[s]]; tot += c; st.extend(ch)
    return tot, seen
import time, math
cur, used = cost(); best = cur; bestc = dict(choice); print('init', cur, flush=True)
t0 = time.time(); T = 2.0
while time.time() - t0 < secs:
    s = random.choice(list(used))
    if len(methods[s]) < 2: continue
    old = choice[s]; choice[s] = random.randrange(len(methods[s]))
    if choice[s] == old: continue
    new, nu = cost()
    if new <= cur or random.random() < math.exp((cur - new) / T):
        cur, used = new, nu
        if cur < best: best = cur; bestc = dict(choice); print('best', best, round(time.time() - t0), flush=True)
    else: choice[s] = old
    T = max(0.3, 2.0 * (1 - (time.time() - t0) / secs))
chosen = {s: methods[s][bestc[s]] for s in keys}
pickle.dump((goal, chosen), open('ls_%d%d_%d.pkl' % (m, n, seed), 'wb')); print('final', best)
