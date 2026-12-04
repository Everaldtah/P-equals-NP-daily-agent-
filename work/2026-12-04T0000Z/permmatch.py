# permmatch.py T: is table T (6x6, bit 6i+j) equal, up to row/col permutation, transpose and complement, to a table
# with a merged circuit (harvest.json)? Prints matches with sizes.
import sys, json, itertools
T = int(sys.argv[1])
H = json.load(open('harvest.json'))
def rows(t): return [(t >> (6 * i)) & 63 for i in range(6)]
def tr(t): return sum(((t >> (6 * i + j)) & 1) << (6 * j + i) for i in range(6) for j in range(6))
perms = list(itertools.permutations(range(6)))
ctab = [[sum(((r >> j) & 1) << p[j] for j in range(6)) for r in range(64)] for p in perms]
def variants(t):
    out = set()
    for tt in (t, tr(t)):
        R = rows(tt)
        for rp in perms:
            RR = [R[rp[i]] for i in range(6)]
            for ct in ctab:
                out.add(sum(ct[RR[i]] << (6 * i) for i in range(6)))
    return out
V = variants(T); FULL = (1 << 36) - 1
print('variants', len(V))
best = {}
for f, t, S, o, g in H:
    if t is None: continue
    if t in V: print('MATCH', f, S, g)
    if (FULL ^ t) in V: print('COMPLEMENT MATCH', f, S, g)
