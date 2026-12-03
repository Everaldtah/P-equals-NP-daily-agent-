#!/usr/bin/env python3
# pbgen.py: kernel-checked exhaustive lower bound "every AND/OR/NOT fan-in-2 circuit for the n-input table T has
# >= val gates" in the format of the merged V_meta_125689__k10 (namespace PB, theorem prove_base): a forward search
# over multisets of live wires, restricted to (false point, true point) pairs, pruned by `covers`, with the level
# tables stored as parent/move codes (PT) and sorted 32-bit hashes (HB/HT).
# Library use:  generic(ns) -> Lean text of the PB section (copied from the merged file, namespace renamed)
#               leaf(n, T, val, name) -> Lean text of `namespace PB.<name> ... theorem lower ... end PB.<name>`
#               (to be placed inside `namespace <ns>`), or raises if the search finds the bound false / collisions.
# CLI test:     pbgen.py n T val out.lean   (standalone file, namespace PEqualNP.Outside.PBTest)
import sys, os
HERE = os.path.dirname(os.path.abspath(__file__))
FORK = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'pequalnp-proofs'))
SRC = os.path.join(FORK, 'lean/PEqualNP/Outside/V_meta_125689__k10.lean')
P64 = 11400714819323198549
def hw(w): return (w % P64 + 317) ** 3 % P64 + 1
def hk(zs): return sum(hw(w) for w in zs) % 4294967291

def generic(ns):
    L = open(SRC, encoding='utf-8').read().split('\n')
    a = L.index('namespace PEqualNP.Outside.V_meta_125689__k10.PB')
    b = L.index('end PEqualNP.Outside.V_meta_125689__k10.PB')
    return '\n'.join(L[a:b + 1]).replace('PEqualNP.Outside.V_meta_125689__k10', ns)

HEADER = ('import PEqualNP.Defs\nimport PEqualNP.Library.LRAT.LinkN2\nimport Mathlib.Data.List.Sublists\n'
          'import Mathlib.Data.Nat.Bitwise\nimport Mathlib.Tactic.ByContra\nimport Mathlib.Tactic.GRewrite\n'
          'import Mathlib.Tactic.IntervalCases\nimport Mathlib.Tactic.Tauto\n')

def search(n, T, cap):
    """Return (k, rows, xs, levels) where levels[s] = list of (state tuple, parent idx, code) sorted by hash,
    or raise ValueError."""
    F = [v for v in range(1 << n) if not (T >> v) & 1]
    Tr = [v for v in range(1 << n) if (T >> v) & 1]
    if not F or not Tr: raise ValueError('constant')
    k = len(F) * len(Tr)
    rows = [f for f in F for _ in Tr] + [t for _ in F for t in Tr]
    m = (1 << (2 * k)) - 1; lo = (1 << k) - 1; goal = lo << k
    def enc(fn): return sum(1 << r for r, v in enumerate(rows) if fn(v))
    xs = [enc(lambda v, i=i: (v >> i) & 1) for i in range(n)]
    assert enc(lambda v: (T >> v) & 1) == goal
    def cov(ws):
        c = 0
        for a in ws: c |= a ^ (a >> k)
        return c & lo
    def covup(ws):
        c = 0
        for a in ws: c |= (a >> k) & (a ^ lo)
        return c & lo
    def covers(s, ws):
        return (covup(ws) if len(ws) == s + 1 else cov(ws)) == lo
    def succ(ws, slack):
        # exactly the candidates of `next` (Lean), with their mv codes
        for p, a in enumerate(ws):
            ra = list(ws); ra.remove(a)
            if slack >= 1:
                for neg in (False, True):
                    w = a ^ m if neg else a
                    op = 1 if neg else 0
                    yield p + 256 * op, [w] + ra
                    if slack >= 2: yield p + 256 * op + 1024, [w, a] + ra
            for b in ra:
                if not a <= b: continue
                r = list(ra); r.remove(b)
                ib = ws.index(b)
                for conj in (False, True):
                    w = (a & b) if conj else (a | b)
                    op = 2 if conj else 3
                    base = p + 16 * ib + 256 * op
                    yield base, [w] + r
                    if slack >= 1:
                        yield base + 1024, [w, a] + r
                        yield base + 2048, [w, b] + r
                    if slack >= 2: yield base + 3072, [w, a, b] + r
    def mv(c, ws):  # mirror of Lean mv, to double-check codes
        a = ws[c % 16] if c % 16 < len(ws) else 0
        b = ws[c // 16 % 16] if c // 16 % 16 < len(ws) else 0
        op = c // 256 % 4
        r = list(ws)
        if a in r: r.remove(a)
        if op >= 2 and b in r: r.remove(b)
        w = a if op == 0 else a ^ m if op == 1 else a & b if op == 2 else a | b
        res = [w]
        if c // 1024 % 2 == 1: res.append(a)
        if op >= 2 and c // 2048 % 2 == 1: res.append(b)
        return res + r
    levels = {cap: [(tuple(xs), 0, 0)]}
    for s in range(cap - 1, -1, -1):
        seen = {}
        for pi, (ws, _, _) in enumerate(levels[s + 1]):
            ws = list(ws)
            slack = max(0, s + 2 - len(ws))
            for c, zs in succ(ws, slack):
                if not covers(s, zs): continue
                key = tuple(sorted(zs))
                if key not in seen:
                    assert mv(c, ws) == zs, (c, ws, zs)
                    seen[key] = (tuple(zs), pi, c)
        if s == 0 and any(st[0] == (goal,) for st in seen.values()):
            raise ValueError('bound false: a run reaches the goal')
        lv = sorted(seen.values(), key=lambda e: hk(e[0]))
        hs = [hk(e[0]) for e in lv]
        if len(set(hs)) != len(hs) and not os.environ.get('PB_CHECK'): raise ValueError(f'hash collision at level {s}')
        levels[s] = lv
        print(f'level {s}: {len(lv)} states', file=sys.stderr)
    return k, rows, xs, levels

def pack(vals, w):
    return sum(v << (w * i) for i, v in enumerate(vals))
def fw(x):
    if x < (1 << 64): return hex(x)
    words = []
    while x: words.append(x & ((1 << 64) - 1)); x >>= 64
    return 'fw [' + ', '.join(hex(v) for v in reversed(words)) + ']'

def leaf(n, T, val, name, chunk=int(os.environ.get("PB_CHUNK", "48"))):
    cap = val - 1
    k, rows, xs, levels = search(n, T, cap)
    if max(len(v) for v in levels.values()) > 65536: raise ValueError('a level has more than 65536 states')
    o = []
    o.append(f'namespace PB.{name}')
    o.append(f'def fT : BFn {n} := fun x => ({T} : ℕ).testBit (tableIndex x)')
    o.append(f'def rowsT : List ℕ := [{", ".join(map(str, rows))}]')
    o.append('def poolT : List ℕ := []')
    o.append(f'def xsT : List ℕ := [{", ".join(fw(x) for x in xs)}]')
    NN = {s: len(levels[s]) for s in levels}
    o.append('def NN : ℕ → ℕ')
    for s in sorted(NN):
        if NN[s]: o.append(f'  | {s} => {NN[s]}')
    o.append('  | _ => 0')
    lv = [s for s in range(cap) if NN[s]]
    for s in lv:
        hs = [hk(e[0]) for e in levels[s]]
        blocks = [hs[i:i + 64] for i in range(0, len(hs), 64)]
        o.append('set_option maxRecDepth 100000 in')
        o.append(f'def HTl{s} : List ℕ := [{", ".join(fw(pack(b + [0xffffffff] * (64 - len(b)), 32)) for b in blocks)}]')
    o.append('def NB : ℕ → ℕ')
    for s in lv: o.append(f'  | {s} => {(NN[s] + 63) // 64}')
    o.append('  | _ => 0')
    o.append('def HB : ℕ → ℕ')
    for s in lv:
        hs = [hk(e[0]) for e in levels[s]]
        o.append(f'  | {s} => {fw(pack(hs[::64], 32))}')
    o.append('  | _ => 0')
    o.append('def HT (s b : ℕ) : ℕ :=\n  match s with')
    for s in lv: o.append(f'  | {s} => HTl{s}.getD b 0')
    o.append('  | _ => 0')
    for s in lv:
        es = [e[1] * 4096 + e[2] for e in levels[s]]
        blocks = [es[i:i + 64] for i in range(0, len(es), 64)]
        o.append('set_option maxRecDepth 100000 in')
        o.append(f'def PTl{s} : List ℕ := [{", ".join(fw(pack(b, 28)) for b in blocks)}]')
    o.append('def PT (s b : ℕ) : ℕ :=\n  match s with')
    for s in lv: o.append(f'  | {s} => PTl{s}.getD b 0')
    o.append('  | _ => 0')
    o.append(f'def Z (s : ℕ) := bar {k} (Sgen {k} {cap} xsT PT) NN (idxGen NB HB HT) id poolT s')
    for s in range(cap + 1):
        N = NN.get(s, 0)
        if N == 0:
            o.append(f'theorem z_{s} : span (Z {s}) 0 0 = true := rfl'); continue
        parts = []
        for st in range(0, N, chunk):
            ln = min(chunk, N - st)
            nm = f'h_{s}_{st}_{ln}'
            o.append(f'theorem {nm} : span (Z {s}) {ln} {st} = true := by decide +kernel')
            parts.append((nm, st, ln))
        while len(parts) > 1:
            nxt = []
            for i in range(0, len(parts) - 1, 2):
                (n1, o1, l1), (n2, o2, l2) = parts[i], parts[i + 1]
                nm = f'j_{s}_{o1}_{l1 + l2}'
                o.append(f'theorem {nm} : span (Z {s}) {l1 + l2} {o1} = true := @span_join (Z {s}) {l1} {o1} {l2} {n1} {n2}')
                nxt.append((nm, o1, l1 + l2))
            if len(parts) % 2: nxt.append(parts[-1])
            parts = nxt
        o.append(f'theorem z_{s} : span (Z {s}) {N} 0 = true := {parts[0][0]}')
    y1 = next(v for v in range(1 << n) if (T >> v) & 1); y0 = next(v for v in range(1 << n) if not (T >> v) & 1)
    o.append('')
    o.append('set_option maxRecDepth 1000000 in')
    o.append(f'theorem lower : ∀ t : ℕ, HasCircuitSize {n} fT t → {val} ≤ t := by')
    o.append(f'  refine prove_base {n} {k} {cap} fT rowsT xsT poolT NN NB HB HT PT')
    o.append(f'    ⟨fun i => ({y0} : ℕ).testBit i.val, fun i => ({y1} : ℕ).testBit i.val, by decide +kernel⟩')
    o.append('    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)')
    o.append('    (fun s hs => by')
    o.append('      interval_cases s')
    for s in range(cap + 1):
        o.append(f'      · exact fun i hi => span_ok z_{s} i (Nat.zero_le i) hi')
    o.append('    )')
    o.append(f'end PB.{name}')
    return '\n'.join(o) + '\n'

if __name__ == '__main__':
    n, T, val, out = int(sys.argv[1]), int(sys.argv[2], 0), int(sys.argv[3]), sys.argv[4]
    ns = 'PEqualNP.Outside.PBTest'
    txt = HEADER + '\n' + generic(ns) + f'\n\nnamespace {ns}\nopen PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity\n\n' \
        + 'def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c\n\n' \
        + leaf(n, T, val, 'Lf0') + f'\nend {ns}\n'
    open(out, 'w', encoding='utf-8').write(txt)
    print('wrote', out, len(txt.encode()), 'bytes')
