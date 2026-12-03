# fanchk.py T V: for each restriction x_i=c of the 6-input T, does PB prove it needs >= V gates? (FAN1 i:op if so)
import sys, os, subprocess
sys.path.insert(0, '/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/tools/ge')
from gelib import restrict
import pbgen
T = int(sys.argv[1]); V = int(sys.argv[2])
for i in range(6):
    for c in (0, 1):
        R = restrict(6, T, i, c)
        if not all(restrict(5, R, j, 0) != restrict(5, R, j, 1) for j in range(5)):
            print(i, c, R, 'skip (inessential input)', flush=True); continue
        try:
            pbgen.search(5, R, V - 1); ok = True
        except Exception as e: ok = 'reaches the goal' not in str(e)
        print(i, c, R, 'NEEDS>=%d' % V if ok else 'less', flush=True)
