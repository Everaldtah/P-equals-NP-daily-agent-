# emit.py PROOF.json UNIT BOUND OUT: forward list of lines [clause, hint]; clause = [[i,j,sign],...]; hint = null (axiom) or [a,b,[i,j]]
import json, sys
lines = json.load(open(sys.argv[1])); U = sys.argv[2]; B = int(sys.argv[3]); out = sys.argv[4]
uid = U.replace('-', '_'); m, n = 5, 4
def C(c): return frozenset((i, j, s) for i, j, s in c)
axs = set([frozenset((i, j, 1) for j in range(n)) for i in range(m)]) | set(
    frozenset([(i, j, 0), (k, j, 0)]) for j in range(n) for i in range(m) for k in range(m) if i != k)
for k, (c, h) in enumerate(lines):
    c = C(c)
    if h is None: assert c in axs, k
    else:
        a, b, (pi, pj) = h; assert a < k and b < k
        A, Bc = C(lines[a][0]), C(lines[b][0])
        assert (pi, pj, 1) in A and (pi, pj, 0) in Bc, k
        assert c == (A - {(pi, pj, 1)}) | (Bc - {(pi, pj, 0)}), k
assert any(len(c) == 0 for c, _ in lines) and len(lines) <= B
print('verified', len(lines), 'lines', file=sys.stderr)
def lit(i, j, s): return '((%d, %d), %s)' % (i, j, 'true' if s else 'false')
def cs(c):
    c = sorted(c)
    return '∅' if not c else '{' + ', '.join(lit(*x) for x in c) + '}'
rows = []
N = len(lines)
for k in range(N - 1, -1, -1):
    c, h = lines[k]
    if h is None: hs = 'none'
    else:
        a, b, (pi, pj) = h; hs = 'some (%d, %d, (%d, %d))' % (k - 1 - a, k - 1 - b, pi, pj)
    rows.append('  (%s, %s)' % (cs(c), hs))
head = open('head724.txt').read().replace('L_pcx_724', uid)
ns = 'PEqualNP.Outside.' + uid
txt = head + 'def cert : List (Clause (Fin 5 × Fin 4) × Option (ℕ × ℕ × (Fin 5 × Fin 4))) := [\n' + ',\n'.join(rows) + ']\n\n'
txt += '''set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : chkR (axPHP 5 4) cert = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hm : (∅ : Clause (Fin 5 × Fin 4)) ∈ cert.map Prod.fst := by decide +kernel

set_option maxRecDepth 100000 in
theorem hl : (cert.map Prod.fst).length ≤ %d := by decide +kernel

end %s

theorem %s : (∃ π : List (PEqualNP.ProofComplexity.Clause (Fin 5 × Fin 4)), PEqualNP.ProofComplexity.IsRefutation (PEqualNP.ProofComplexity.PHP 5 4) π ∧ π.length ≤ %d) := by
  exact ⟨%s.cert.map Prod.fst, ⟨%s.chkR_sound _ (%s.axPHP 5 4) (%s.axPHP_sound 5 4) _ %s.hc, %s.hm⟩, %s.hl⟩
''' % (B, ns, ns, B, ns, ns, ns, ns, ns, ns, ns)
open(out, 'w').write(txt)
