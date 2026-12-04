# harvest.py: list 6x6 (ReadsBack 12) circuits in merged fork files: file, table, size, gates
import re, glob, os, json
D = '/home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs/lean/PEqualNP/Outside'
out = []
for f in glob.glob(D + '/*.lean'):
    s = open(f, errors='ignore').read()
    if 'ReadsBack 12' not in s: continue
    mt = re.search(r'Nat\.testBit (\d+) \(6 \* i\.val', s)
    T = int(mt.group(1)) if mt else None
    ms = list(re.finditer(r'⟨\[((?:\s*⟨\.(?:and|or|not), \[\d+(?:, \d+)?\]⟩,?)+)\s*\], (\d+)⟩', s))
    ms += list(re.finditer(r'gates\s*:=\s*\[((?:\s*⟨(?:GateOp)?\.(?:and|or|not), \[\d+(?:, \d+)?\]⟩,?)+)\s*\]\s*output\s*:=\s*(\d+)', s))
    for m in ms:
        gs = re.findall(r'⟨(?:GateOp)?\.(and|or|not), \[(\d+)(?:, (\d+))?\]⟩', m.group(1))
        out.append((os.path.basename(f), T, len(gs), int(m.group(2)), ';'.join(o + ' ' + a + ((' ' + b) if b else '') for o, a, b in gs)))
json.dump(out, open('harvest.json', 'w'))
print(len(out))
from collections import Counter
print(Counter((x[2], x[0].split('__')[-1]) for x in out).most_common(40))
