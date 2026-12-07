import re,sys
s=open('/home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs/lean/PEqualNP/Outside/L_pcx_141.lean').read()
L={}
for m in re.finditer(r'def l(\d+) : LinClause VV := \(\{(.*?)\} : LinClause VV\)',s):
    i=int(m.group(1)); body=m.group(2)
    lits=re.findall(r'\{\((\d), (\d)\)\} : Finset VV\), (true|false)',body)
    L[i]=sorted(((int(a),int(b)),t=='true') for a,b,t in lits)
if 'def l' in s and not L: print('noparse')
# empty clause
for m in re.finditer(r'def l(\d+) : LinClause VV := ∅',s): L[int(m.group(1))]=[]
def show(c): return ' ∨ '.join(('' if t else '¬')+'abcd'[a]+str(b+1) for (a,b),t in c) or '⊥'
steps=re.findall(r'theorem d(\d+) .*?\n  IsLinDerivation\.(\w+)(?: \(C := l(\d+)\) \(D := l(\d+)\))?',s)
for d,kind,c,dd in steps:
    print(d,kind,c,dd)
for i in sorted(L): print(i, show(L[i]))
