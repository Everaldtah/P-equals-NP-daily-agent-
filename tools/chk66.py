# chk66.py T "gates": verify a fan-in-2 gate list (wires 0..5 rows, 6..11 cols, gates 12.., output last) on the 36 one-hot points
import sys
T = int(sys.argv[1]); gl = [g.split() for g in sys.argv[2].split(';') if g.strip()]
ok = True
for i in range(6):
    for j in range(6):
        v = [1 if k == i else 0 for k in range(6)] + [1 if k == j else 0 for k in range(6)]
        for g in gl:
            a = v[int(g[1])]
            v.append(1 - a if g[0] == 'not' else (a & v[int(g[2])] if g[0] == 'and' else a | v[int(g[2])]))
        if v[-1] != (T >> (6 * i + j)) & 1: ok = False
print('OK' if ok else 'WRONG', 'gates', len(gl))
