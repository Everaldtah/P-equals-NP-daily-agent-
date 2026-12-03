# Exact Python mirror of the "bose317" 6x6 value engine (merged V_meta_124972__k13 and siblings):
# nopt / viable / excludes / project / checkPlan / okRoot.  Used to find plans and to estimate kernel cost.
import sys, itertools
from functools import lru_cache

class Eng:
    def __init__(self, P, NT=True):
        self.P = P; self.P60 = 1 << P; self.M60 = (1 << P) - 1; self.M2 = (1 << (2 * P)) - 1
        self.NGOAL = self.M2 ^ self.M60; self.NT = NT; self.nodes = 0
        self.memo = {}

    def nsep0(self, x): return (x % self.P60) & (self.M60 ^ ((x >> self.P) % self.P60))
    def nsepA(self, x): return (self.M60 ^ (x % self.P60)) & ((x >> self.P) % self.P60)
    def nsep1(self, x): return (x % self.P60) ^ ((x >> self.P) % self.P60)
    def nsep(self, d, x): return self.nsep1(x) if d else self.nsep0(x)
    def ncuts(self, d, ws):
        r = 0
        for w in ws: r |= self.nsep(d, w)
        return r
    def isFresh(self, w, ws): return w != 0 and w != self.M2 and w not in ws

    def disjPairGo(self, ws, r0, sA):
        M60 = self.M60
        if not ws: return (r0 | sA) == M60
        if (r0 | sA) == M60: return True
        w, tl = ws[0], ws[1:]
        w0 = self.nsep0(w); wA = self.nsepA(w); suf = self.ncuts(True, tl)
        r1 = r0 | w0; s1 = sA | wA
        def A(): return self.disjPairGo(tl, r1, sA) if (r1 | sA | suf) == M60 else False
        def B(): return self.disjPairGo(tl, r0, s1) if (r0 | s1 | suf) == M60 else False
        if r1 == r0: return B()
        if s1 == sA: return A()
        return A() or B()

    def disjPair(self, ws):
        if self.ncuts(False, ws) == self.M60: return True
        return self.disjPairGo(list(ws), 0, 0)

    def isGoal(self, ws): return len(ws) == 1 and ws[0] == self.M60
    def reach1(self, ws):
        if len(ws) == 1:
            a = ws[0]; return a == self.M60 or (self.NT and a == self.NGOAL)
        if len(ws) == 2:
            a, b = ws; return (a & b) == self.M60 or (a | b) == self.M60
        return False

    @staticmethod
    def ins(w, l):
        for i, x in enumerate(l):
            if w <= x: return l[:i] + [w] + l[i:]
        return l + [w]

    def callChk(self, chkT, chkS, nxt, c):
        if chkT: return self.ncuts(False, c) == self.M60 and nxt(c)
        if chkS: return self.disjPair(c) and nxt(c)
        return nxt(c)

    def uOne(self, d, maxNext, sz, nxt, ws, a, base, pre, post):
        w2 = self.M2 ^ a
        if not self.isFresh(w2, ws): return False
        r = pre[::-1] + post
        if sz <= maxNext and (self.nsep(d, w2) | base) == self.M60:
            if self.callChk(d and sz == maxNext, d and sz + 1 == maxNext, nxt, self.ins(w2, r)): return True
        if sz + 1 <= maxNext:
            if self.callChk(d and sz + 1 == maxNext, d and sz + 2 == maxNext, nxt, self.ins(w2, self.ins(a, r))): return True
        return False

    def uScan(self, d, maxNext, nxt, ws):
        sz = len(ws); pre = []; preCut = 0
        for i, a in enumerate(ws):
            post = ws[i + 1:]
            if self.uOne(d, maxNext, sz, nxt, ws, a, preCut | self.ncuts(d, post), pre, post): return True
            pre = [a] + pre; preCut |= self.nsep(d, a)
        return False

    def bOne(self, d, maxNext, sz, nxt, ws, a, b, sa, sb, base, pre, mid, post, w2):
        if not self.isFresh(w2, ws): return False
        r = pre[::-1] + (mid[::-1] + post)
        M60 = self.M60; ns = self.nsep(d, w2)
        if max(sz - 1, 0) <= maxNext and (ns | base) == M60:
            if self.callChk(False, d and sz == maxNext, nxt, self.ins(w2, r)): return True
        if sz <= maxNext and (ns | base | sa) == M60:
            if self.callChk(d and sz == maxNext, d and sz + 1 == maxNext, nxt, self.ins(w2, self.ins(a, r))): return True
        if sz <= maxNext and (ns | base | sb) == M60:
            if self.callChk(d and sz == maxNext, d and sz + 1 == maxNext, nxt, self.ins(w2, self.ins(b, r))): return True
        if sz + 1 <= maxNext:
            if self.callChk(d and sz + 1 == maxNext, d and sz + 2 == maxNext, nxt, self.ins(w2, self.ins(a, self.ins(b, r)))): return True
        return False

    def bScan(self, d, maxNext, nxt, ws):
        sz = len(ws); pre = []; preCut = 0
        for i, a in enumerate(ws):
            sa = self.nsep(d, a); rest = ws[i + 1:]
            mid = []; midCut = 0
            for j, b in enumerate(rest):
                post = rest[j + 1:]
                base = preCut | midCut | self.ncuts(d, post)
                sb = self.nsep(d, b)
                if self.bOne(d, maxNext, sz, nxt, ws, a, b, sa, sb, base, pre, mid, post, a & b): return True
                if self.bOne(d, maxNext, sz, nxt, ws, a, b, sa, sb, base, pre, mid, post, a | b): return True
                mid = [b] + mid; midCut |= sb
            pre = [a] + pre; preCut |= sa
        return False

    def stepF(self, k1, nxt, ws):
        self.nodes += 1
        if getattr(self, 'cap', 0) and self.nodes > self.cap: raise OverflowError
        sz = len(ws); cap = k1 + 2
        tight = (sz == cap) if self.NT else True
        if self.isGoal(ws): return True
        if tight:
            if self.ncuts(False, ws) == self.M60: return self.bScan(False, k1 + 1, nxt, ws)
            return False
        return self.bScan(True, k1 + 1, nxt, ws) or self.uScan(True, k1 + 1, nxt, ws)

    def nopt1(self, k, ws):
        key = (k, tuple(ws))
        if key in self.memo:
            self.nodes += self.memo[key][1]; return self.memo[key][0]
        n0 = self.nodes
        if k == 0: self.nodes += 1; r = self.reach1(ws)
        else: r = self.stepF(k, lambda c: self.nopt1(k - 1, c), ws)
        self.memo[key] = (r, self.nodes - n0)
        return r

    def nopt(self, k, ws):
        if k == 0: return self.isGoal(ws)
        return self.nopt1(k - 1, list(ws))

    def viable(self, k, ws):
        L = len(ws)
        if not L <= k + 1: return False
        if L == k + 1: return self.ncuts(False, ws) == self.M60
        if L == k: return self.disjPair(ws)
        return self.ncuts(True, ws) == self.M60

    def excludes(self, k, av):
        # List.sublists order is irrelevant for the boolean result
        for m in range(len(av) + 1):
            for l in itertools.combinations(av, m):
                l = list(l)
                if self.viable(k, l) and self.nopt(k, l): return False
        return True

    def project(self, keep, p, q, x):
        M2, M60, NG = self.M2, self.M60, self.NGOAL
        return ((x & keep) & M2) | ((M2 ^ keep) & ((M60 if (x >> p) & 1 else 0) | (NG if (x >> q) & 1 else 0)))

    def dead(self, x): return x == 0 or x == self.M2

    def checkPlan(self, l, keep, p, q, K):
        # K = k1 of the file (value-1), e.g. 12 for k13
        if not (p < self.P and self.P <= q < 2 * self.P): return False
        fl = [self.project(keep, p, q, x) for x in l]
        xs = [y for y in fl if not self.dead(y)]
        if len(set(xs)) != len(xs): return False
        lost = len({x for x in l if self.dead(self.project(keep, p, q, x))})
        kk = max(K - lost, 0)
        return self.excludes(kk, xs)

    def okRoot(self, l, NIN):
        # NIN = 12 in the file text (number of inputs, also K for k13? see generator)
        raise NotImplementedError

def maskOf(s, xs):
    r = 0
    for i, x in enumerate(xs):
        if (s >> i) & 1: r |= x
    return r

def okRoot(E, l, K):
    if not l or not len(l) <= K + 1: return False
    d = E.NT and len(l) != K + 1
    if E.ncuts(d, l) != E.M60: return False
    if E.NT and len(l) == K: return E.disjPair(l)
    return True

def parse_file(path):
    import re
    s = open(path).read()
    big = {}
    def ev(expr):
        expr = expr.replace('Nat.lor', 'LOR').replace('Nat.shiftLeft', 'SHL')
        return eval(expr, {'LOR': lambda a, b: a | b, 'SHL': lambda a, b: a << b})
    for m in re.finditer(r'def bigNat_(\d+) : Nat := (.*)', s):
        e = m.group(2).replace('(Nat.lor', 'LOR(').replace('(Nat.shiftLeft', 'SHL(')
        e = re.sub(r'(LOR\(|SHL\()\s*', r'\1', e)
        # convert "LOR( a b)" style: tokens separated by spaces -> commas
        e = re.sub(r'(0x[0-9a-f]+|\d+|\))\s+(?=[0-9(LS])', r'\1, ', e)
        big[int(m.group(1))] = eval(e, {'LOR': lambda a, b: a | b, 'SHL': lambda a, b: a << b})
    P = int(re.search(r'def P : ℕ := (\d+)', s).group(1))
    rows = re.search(r'def rows2P : List \(Fin 6 × Fin 6\) := \[(.*?)\]', s, re.S).group(1)
    rows2P = [tuple(map(int, t)) for t in re.findall(r'\((\d),(\d)\)', rows)]
    inp = [big[int(i)] for i in re.findall(r'bigNat_(\d+)', re.search(r'def INP2P : List ℕ := \[(.*?)\]', s).group(1))]
    plans = [tuple(map(int, t)) for t in re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)', re.search(r'def plans : List \(ℕ × ℕ × ℕ × ℕ\) := \[(.*?)\]', s, re.S).group(1))]
    rl = re.search(r'def ROOTSL : List \(List ℕ\) := \[(.*?)\]\]', s, re.S).group(1) + ']'
    roots = [[big[int(i)] for i in re.findall(r'bigNat_(\d+)', r)] for r in re.findall(r'\[([^\[\]]*)\]', rl)]
    T = int(re.search(r'hGOAL_eq : enc \(rows2P.map \(fun p => \((\d+) : ℕ\)', s).group(1))
    K = int(re.search(r'excludes \((\d+) - lost', s).group(1))
    return dict(big=big, P=P, rows2P=rows2P, INP=inp, plans=plans, roots=roots, T=T, K=K)
