# gen.py m n DAG.pkl OUT.json : turn the chosen state DAG into forward resolution lines (all axioms first)
import sys, pickle, json
m, n = int(sys.argv[1]), int(sys.argv[2]); goal, chosen = pickle.load(open(sys.argv[3], 'rb'))
lines = []; idx = {}
def add(c, h):
    c = frozenset(c)
    if c in idx: return idx[c]
    idx[c] = len(lines); lines.append((c, h)); return idx[c]
for i in range(m): add([(i, j, 1) for j in range(n)], None)
for j in range(n):
    for i in range(m):
        for k in range(i + 1, m): add([(i, j, 0), (k, j, 0)], None)
def hax(a, b, j): return idx[frozenset([(a, j, 0), (b, j, 0)])]
def res(a, b, piv):
    A, B = lines[a][0], lines[b][0]; i, j = piv
    assert (i, j, 1) in A and (i, j, 0) in B
    return add((A - {(i, j, 1)}) | (B - {(i, j, 0)}), (a, b, [i, j]))
memo = {}
def build(s):
    if s in memo: return memo[s]
    cost, ch, tag = chosen[s]
    if tag[0] == 'ax':
        r = idx[frozenset((s[1], j, 1) for j in range(n))]
    elif tag[0] == 'p':
        (p, h) = tag[1]; q = s[1]
        r = res(build(ch[0]), hax(q, p, h), (q, h))
    elif tag[0] == 'a':
        q = tag[1]; cur = build(ch[0])
        for c in ch[1:]:
            (qq, j) = [x for x in c[2] if x[0] == q][0]
            cur = res(cur, build(c), (q, j))
        r = cur
    elif tag[0] == 'b':
        _, p, h = tag; cur = build(ch[0])
        for i in sorted(s[0]): cur = res(cur, hax(i, p, h), (i, h))
        r = cur
    memo[s] = r; return r
build(goal)
print(len(lines), 'lines', file=sys.stderr)
json.dump([[sorted(c), h] for c, h in lines], open(sys.argv[4], 'w'))
