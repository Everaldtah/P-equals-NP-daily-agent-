#!/usr/bin/env python3
# auto.py UNIT_NUM T DIR : 6-input exact-size VALUE unit, end to end.
# 1. b = gate-elimination bound with 4-input leaves capped at 7 (certifiable).
# 2. FAN1 constraints from restrictions needing >= b-1 gates; synth.py at S=b (sound only for S=b).
# 3. SAT -> value = b: write DIR/V_meta_NUM__k<b>.lean with gefile.py (then build it with lake env lean).
#    UNSAT -> value > b: not certifiable with these leaves, release.
import sys, os, subprocess
HERE = os.path.dirname(os.path.abspath(__file__))
os.environ['GE_CAP'] = '4:7'
sys.path.insert(0, HERE)
from gelib import B, restrict, set_leaf
num, T, D = sys.argv[1], int(sys.argv[2], 0), sys.argv[3]
os.makedirs(D, exist_ok=True)
set_leaf(4)
b, mv = B(6, T)
print('certifiable bound', b, mv, flush=True)
import gelib
gelib.CAP.clear(); set_leaf(4)  # FAN1 may use the uncapped (sound) bounds
bx = B(6, T)[0]
if bx > b:
    print('exact-leaf bound', bx, '> certifiable', b, ': value >', b); sys.exit(1)
fan = []
for i in range(6):
    for c in (0, 1):
        if B(5, restrict(6, T, i, c))[0] >= b - 1:
            fan.append(f'{i}:{"and" if c else "or"}')
# a variable listed twice with different ops cannot be (both restrictions keep only one gate): then S=b is UNSAT anyway
print('FAN1', fan, flush=True)
env = dict(os.environ, FAN1=','.join(fan))
r = subprocess.run([sys.executable, os.path.join(HERE, 'synth.py'), '6', str(T), str(b)], env=env, capture_output=True, text=True)
print(r.stdout.strip(), flush=True)
if not r.stdout.startswith('SAT'):
    print('value >', b, ': not certifiable'); sys.exit(1)
gates = r.stdout.split(' ', 1)[1].strip()
out = os.path.join(D, f'V_meta_{num}__k{b}.lean')
env['PATH'] = '/tmp/cad/src/build:' + env['PATH']
subprocess.run([sys.executable, os.path.join(HERE, 'gefile.py'), num, '6', str(T), str(b), gates, out, '4', D], env=env, check=True)
print('FILE', out)
