# match an n-input table (and its restrictions) against merged value theorems in vdb.txt up to input permutation
import sys, itertools
from gelib import restrict
db = {}
for l in open(__file__.rsplit('/',1)[0] + '/vdb.txt'):
    mod, n, T, k = l.split(); db.setdefault((int(n), int(T)), []).append((mod, int(k)))
def perms(n, T):
    for p in itertools.permutations(range(n)):
        R = 0
        for x in range(1 << n):
            y = 0
            for i in range(n):
                if (x >> i) & 1: y |= 1 << p[i]
            if (T >> y) & 1: R |= 1 << x
        yield p, R
def find(n, T):
    return [(p, db[(n, R)]) for p, R in perms(n, T) if (n, R) in db]
if __name__ == '__main__':
    n = int(sys.argv[1]); T = int(sys.argv[2], 0)
    print('self', find(n, T)[:3])
    for i in range(n):
        for c in (0, 1):
            r = find(n - 1, restrict(n, T, i, c))
            if r: print('restrict', i, c, r[:2])
