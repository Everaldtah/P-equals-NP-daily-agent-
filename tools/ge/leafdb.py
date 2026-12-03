# build leafdb.json from grep output: (n,T) -> best (K, module, theorem) among merged theorems
#   theorem NAME : ∀ t : ℕ, HasCircuitSize n FDEF t → K ≤ t   with   def FDEF (x : Fin n → Bool) : Bool := (T : ℕ).testBit (tableIndex x)
import re, json, sys
defs = {}; thms = []
for l in open(sys.argv[1], encoding='utf-8'):
    f, rest = l.split(':', 1)
    m = re.match(r'(?:noncomputable )?def (\S+) \(x : Fin (\d) → Bool\) : Bool := \((\S+) : ℕ\)', rest)
    if m:
        try: defs[(f, m.group(1))] = (int(m.group(2)), int(m.group(3), 0))
        except ValueError: pass
        continue
    m = re.match(r'theorem (\S+) : ∀ t : ℕ, (?:PEqualNP\.MetaComplexity\.)?HasCircuitSize (\d) (\S+) t → (\d+) ≤ t', rest)
    if m: thms.append((f, m.group(1), int(m.group(2)), m.group(3), int(m.group(4))))
db = {}
for f, th, n, fd, K in thms:
    if (f, fd) not in defs: continue
    n2, T = defs[(f, fd)]
    if n2 != n: continue
    key = f'{n}:{T}'
    if key not in db or db[key][0] < K: db[key] = (K, f[:-5], th, fd)
json.dump(db, open(sys.argv[2], 'w'))
from collections import Counter
print(len(db), sorted(Counter((k.split(':')[0], v[0]) for k, v in db.items()).items()))
