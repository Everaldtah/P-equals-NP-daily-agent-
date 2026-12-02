# gate-elimination lower bound with exact small leaves (see gefile.py). Exact sizes cached in exact_cache.json.
import sys, os, json, functools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from exact import sat_size
CACHE = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'exact_cache.json')
memo = {}
if os.path.exists(CACHE):
    memo = {tuple(map(int, k.split(':'))): v for k, v in json.load(open(CACHE)).items()}
LEAF = [3]
CAP = {int(a): int(b) for a, b in (x.split(':') for x in os.environ.get('GE_CAP', '').split(',') if x)}  # e.g. GE_CAP=4:7
def set_leaf(l): LEAF[0] = l; B.cache_clear()
def exact(n, T):
    P = 1 << n; full = (1 << P) - 1
    if T == 0 or T == full: return 0
    for i in range(n):
        if T == sum(1 << k for k in range(P) if (k >> i) & 1): return 0
    if (n, T) in memo: return memo[(n, T)]
    S = 1
    while not sat_size(n, T, S): S += 1
    memo[(n, T)] = S
    try:
        d = {}
        if os.path.exists(CACHE): d = json.load(open(CACHE))
        d[f'{n}:{T}'] = S; json.dump(d, open(CACHE + '.tmp', 'w')); os.replace(CACHE + '.tmp', CACHE)
    except Exception: pass
    return S
def restrict(n, T, i, c):
    R = 0
    for k in range(1 << (n - 1)):
        lo = k & ((1 << i) - 1); hi = k >> i
        if (T >> (lo | (c << i) | (hi << (i + 1)))) & 1: R |= 1 << k
    return R
def const(n, T): return T == 0 or T == (1 << (1 << n)) - 1
@functools.lru_cache(None)
def B(n, T):
    if n <= LEAF[0]: return min(exact(n, T), CAP.get(n, 99)), ('leaf',)
    best = (-1, None)
    for i in range(n):
        T0 = restrict(n, T, i, 0); T1 = restrict(n, T, i, 1)
        if T0 == T1: continue
        bs = {}
        for c, Tc in ((0, T0), (1, T1)):
            if not const(n - 1, Tc): bs[c] = B(n - 1, Tc)[0]
        for c in bs:
            if 1 + bs[c] > best[0]: best = (1 + bs[c], ('one', i, c))
        if len(bs) == 2 and 2 + min(bs.values()) > best[0]: best = (2 + min(bs.values()), ('two', i))
    return best
if __name__ == '__main__':
    n = int(sys.argv[1]); T = int(sys.argv[2], 0); set_leaf(int(sys.argv[3]) if len(sys.argv) > 3 else 3)
    print(B(n, T))
