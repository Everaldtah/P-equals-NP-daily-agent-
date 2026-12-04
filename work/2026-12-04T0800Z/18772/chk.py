import sys, ast
blocks = ast.literal_eval(sys.argv[1])
colors = range(3)
def pathCount(e, d):
    return len([w for w in range(2 ** (e[0] - 1)) if (e[1] + sum(2 if (w >> i) & 1 else 1 for i in range(e[0] - 1))) % 3 == d])
def prod(l):
    r = 1
    for x in l: r *= x
    return r
tab = [[prod([pathCount(e, d) for e in b]) for d in colors] for b in blocks]
def atDelta(b, x, y):
    t = tab[b] if b < len(tab) else []
    i = (y + 3 - x) % 3
    return t[i] if i < len(t) else 0
def ways(y): return [atDelta(0, 0, m) * atDelta(1, m, y) for m in colors]
print([sum(ways(y)) for y in colors], [len([v for v in ways(y) if v != 0]) for y in colors])
