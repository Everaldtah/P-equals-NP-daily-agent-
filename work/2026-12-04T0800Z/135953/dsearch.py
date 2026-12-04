# dsearch.py T S D secs_per_try seed0: repeat cgp.py 6 T S until a circuit of exactly S gates with depth <= D appears
import subprocess, sys
T, S, D, secs, s0 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], int(sys.argv[5])
seen = set()
for seed in range(s0, s0 + 100000):
    r = subprocess.run(['python3', '../../../tools/ge/cgp.py', '6', T, str(S), secs, str(seed), '27'], capture_output=True, text=True)
    out = r.stdout.strip().split('\n')[-1]
    if not out.startswith('SAT'): print(seed, out, flush=True); continue
    gs = [g.split() for g in out[4:].split(';')]
    dep = [0] * 6
    for g in gs: dep.append(1 + max(dep[int(a)] for a in g[1:]))
    key = out
    print(seed, len(gs), 'depth', dep[-1], out if key not in seen else 'dup', flush=True); seen.add(key)
    if len(gs) == S and dep[-1] <= D: print('FOUND', out, flush=True); break
