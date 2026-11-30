# Lean file for a mono7 positive twin ("Increasing seven-input function with table T: each fan-in-two
# AND/OR/NOT circuit for it has an AND/OR one no larger"), in the format of the merged
# lean/PEqualNP/Outside/L_meta_115313.lean (its generic part, lines 1..1767, is copied verbatim).
# Proof: an AND/OR circuit of m gates; a circuit with a NOT gate has >= m-1 AND-type gates
# (kernel search searchN 0 K over 128 (true,false) point pairs, K = m-3), so size >= m.
# Usage: python3 tools/mono7_cert.py <template L_meta_115313.lean> <uid e.g. L_meta_115491> <T>
#          "<gates: and,4,5;or,3,7;...>" <out wire> <out.lean> [CHUNK]
# Pairs: env PAIRS=file with 'a b' lines (true point, false point); default: all Hamming-1 boundary
# edges, then distance-2 pairs (minimal true point, false point), up to 128.
import sys, os
tmpl, uid, T, gates, outw, outf = sys.argv[1:7]
CHUNK = int(sys.argv[7]) if len(sys.argv) > 7 else 0
T = int(T); outw = int(outw)
G = [(g.split(',')[0], int(g.split(',')[1]), int(g.split(',')[2])) for g in gates.split(';')]
m = len(G); K = m - 3
n = 7
# check the circuit
for x in range(128):
    w = [(x >> i) & 1 for i in range(n)]
    for op, a, b in G: w.append(w[a] & w[b] if op == 'and' else w[a] | w[b])
    assert w[outw] == (T >> x) & 1, x
ones = [x for x in range(128) if (T >> x) & 1]
mins = [x for x in ones if not any(y != x and (y & x) == y for y in ones)]
if os.environ.get('PAIRS'):
    P = [tuple(map(int, l.split())) for l in open(os.environ['PAIRS']) if l.strip()]
else:
    P = [(x, x ^ (1 << i)) for x in ones for i in range(n) if (x >> i) & 1 and not (T >> (x ^ (1 << i))) & 1]
    extra = [(x, y) for x in mins for y in range(128) if not (T >> y) & 1 and bin(x ^ y).count('1') == 2]
    extra += [(x, y) for x in ones if x not in mins for y in range(128) if not (T >> y) & 1 and bin(x ^ y).count('1') == 2]
    for p in extra:
        if len(P) >= 128: break
        if p not in P: P.append(p)
    P = P[:128]
assert len(P) == 128 and len(set(P)) == 128
for a, b in P: assert (T >> a) & 1 and not (T >> b) & 1
rows = []
for i in range(n):
    v = 0
    for k, (a, b) in enumerate(P):
        v |= ((a >> i) & 1) << k
        v |= ((b >> i) & 1) << (128 + k)
    rows.append(v)
assert len(set(rows)) == 7
src = open(tmpl).read().split('\n')
head = '\n'.join(src[:1767]).replace('L_meta_115313', uid)
hx = lambda v: '0x%x' % v
lo64, hi64 = T & (2**64 - 1), T >> 64
head = head.replace(src[3], 'def bigNat_0 : Nat := Nat.lor (Nat.shiftLeft (%s) 64) %s' % (hx(hi64), hx(lo64)))
tail = []
A = tail.append
A('')
A('def F (x : Fin 7 → Bool) : Bool := Nat.testBit bigNat_0 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0)')
A('')
# bound_from_searchN: copy from template with K substituted
bt = '\n'.join(src[1770:1818])
bt = bt.replace('searchN 0 7 (inputs', 'searchN 0 %d (inputs' % K).replace('8 < binaryCost gs', '%d < binaryCost gs' % (K + 1))
bt = bt.replace('run_of_build t 8 _', 'run_of_build t %d _' % (K + 1)).replace('ht\' hD 7 (inputs', 'ht\' hD %d (inputs' % K)
A(bt)
limbs = lambda v: [(v >> (64 * j)) & (2**64 - 1) for j in (3, 2, 1, 0)]
for i, v in enumerate(rows):
    A('def r%d : W := (%s : BitVec 256)' % (i, ' ++ '.join(hx(l) + '#64' for l in limbs(v))))
A('def rows : List W := [%s]' % ', '.join('r%d' % i for i in range(n)))
for i, v in enumerate(rows):
    l = limbs(v)
    A('def n%d : ℕ := (((%s * 2 ^ 64 + %s) * 2 ^ 64 + %s) * 2 ^ 64 + %s)' % (i, hx(l[0]), hx(l[1]), hx(l[2]), hx(l[3])))
A('def rowsN : List ℕ := [%s]' % ', '.join('n%d' % i for i in range(n)))
A('')
A('theorem rows_eq : rows.map BitVec.toNat = rowsN := by\n  decide +kernel\n')
A('theorem only_full : ∀ ws ∈ rowsN.sublists, (decide (ws.length ≤ %d + 2) && cutFull ws) = true → ws = rowsN := by\n  decide +kernel\n' % K)
e = K + 2 - 7
A('def kR : List (ℕ × List ℕ) := kidsRoot %d rowsN\n' % e)
if CHUNK == 0:
    A('set_option maxRecDepth 32000 in\nset_option maxHeartbeats 0 in')
    A('theorem pr : anyK (node 0 %d) kR = false := by\n  decide +kernel\n' % K)
else:
    NK = int(os.environ['NKR'])  # length of kR
    starts = list(range(0, NK, CHUNK))
    for s in starts:
        A('set_option maxRecDepth 32000 in\nset_option maxHeartbeats 0 in')
        if s == starts[-1]:
            A('theorem qr_%d : anyK (node 0 %d) (List.drop %d kR) = false := by\n  decide +kernel' % (s, K, s))
        else:
            A('theorem cr_%d : anyK (node 0 %d) (List.take %d (List.drop %d kR)) = false := by\n  decide +kernel' % (s, K, CHUNK, s))
    for s in reversed(starts[:-1]):
        A('theorem qr_%d : anyK (node 0 %d) (List.drop %d kR) = false :=\n  chainK (node 0 %d) kR %d %d %d rfl cr_%d qr_%d' % (s, K, s, K, s, CHUNK, s + CHUNK, s, s + CHUNK))
    A('theorem pr : anyK (node 0 %d) kR = false := startK _ _ qr_0\n' % K)
A('theorem root_goal : isGoal rowsN = false := by\n  decide +kernel\n')
A('theorem root_false : root 0 %d %d rowsN = false := root_split 0 %d %d rowsN root_goal pr\n' % (K, e, K, e))
A('''theorem reject : searchN 0 %d rowsN = false := by
  unfold searchN
  rw [List.any_eq_false]
  intro ws hws
  cases h : (decide (ws.length ≤ %d + 2) && cutFull ws)
  · simp
  · have heq := only_full ws hws h
    subst heq
    have e : %d + 2 - rowsN.length = %d := by decide
    rw [e, root_false]
    simp
''' % (K, K, K, e))
A('\n'.join(src[1872:1884]))
A('''set_option maxRecDepth 8000 in
theorem bound (gs : List Gate) (o : ℕ) (hg : ∀ g ∈ gs, legal g)
    (he : ∀ x : Fin 7 → Bool, Circuit.eval ⟨gs,o⟩ (List.ofFn x) = F x) : %d < binaryCost gs :=
  bound_from_searchN rows rfl (by decide) (by rw [rows_eq]; exact reject) goal_hi goal_lo sep_hi sep_lo
    (by decide +kernel) gs o hg he
''' % (K + 1))
A(src[1890] + '\n' + src[1891] + '\n')
gl = ', '.join('⟨PEqualNP.CircuitLowerBounds.GateOp.%s, [%d, %d]⟩' % g for g in G)
A('def wg : List PEqualNP.CircuitLowerBounds.Gate := [%s]\n' % gl)
A('theorem wfits : PEqualNP.MetaComplexity.Monotone2 ⟨wg, %d⟩ := by' % outw)
A('  intro g hg\n  simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg')
A('  rcases hg with %s <;> simp\n' % ' | '.join(['rfl'] * m))
A('set_option maxRecDepth 8000 in')
A('theorem weval : ∀ x : Fin 7 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨wg, %d⟩ (List.ofFn x) = Nat.testBit bigNat_0 (∑ i : Fin 7, if x i then 2 ^ (i : ℕ) else 0) := by\n  decide +kernel\n' % outw)
A('end PEqualNP.Outside.%s\n' % uid)
fin = '\n'.join(src[1906:]).replace('L_meta_115313', uid).replace('312082572387519423183511229417300484288', str(T))
fin = fin.replace('⟨PEqualNP.Outside.%s.wg, 16⟩' % uid, '⟨PEqualNP.Outside.%s.wg, %d⟩' % (uid, outw))
fin = fin.replace('.size = 10 := rfl', '.size = %d := rfl' % m)
A(fin)
open(outf, 'w').write(head + '\n' + '\n'.join(tail))
print('K', K, 'e', e, 'pairs', len(P), 'points', len(set(a for a, b in P) | set(b for a, b in P)))
