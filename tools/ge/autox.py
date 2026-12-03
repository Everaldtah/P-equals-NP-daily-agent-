#!/usr/bin/env python3
# autox.py T [S]: exact-leaf (uncapped) gate-elimination bound bx, FAN1 constraints for S=bx (sound only at S=bx),
# then synth.py 6 T bx. Prints the circuit if SAT (value = bx), else value > bx.
import sys, os, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
from gelib import B, restrict, set_leaf
T = int(sys.argv[1], 0); set_leaf(4)
bx = B(6, T)[0]; S = int(sys.argv[2]) if len(sys.argv) > 2 else bx
print('exact-leaf bound', bx, 'synth at', S, flush=True)
fan = []
if S == bx:
    for i in range(6):
        for c in (0, 1):
            if B(5, restrict(6, T, i, c))[0] >= S - 1: fan.append(f'{i}:{"and" if c else "or"}')
print('FAN1', fan, flush=True)
env = dict(os.environ, FAN1=','.join(fan))
r = subprocess.run([sys.executable, os.path.join(HERE, 'synth.py'), '6', str(T), str(S)], env=env, capture_output=True, text=True)
print(r.stdout.strip(), r.stderr.strip()[-500:], flush=True)
