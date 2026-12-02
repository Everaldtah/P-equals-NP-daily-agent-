# usage: v6file.py UNIT_NUM T k "op a b;op a;..." out.lean [chunks]
#   chunks: comma list of root chunk sizes (sum must be len ROOTS), or empty = one decide over all ROOTS
import re,sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from v6gen import consts,bignat
D=os.path.dirname(os.path.abspath(__file__))
num,T,k,gs,out=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],sys.argv[5]
chunks=[int(x) for x in sys.argv[6].split(',')] if len(sys.argv)>6 and sys.argv[6] else None
K1=k-1; name='V_meta_%s__k%d'%(num,k)
head=open(D+'/head.txt').read(); pre=open(D+'/pre.txt').read(); post=open(D+'/post.txt').read()
P,rows,bn=consts(T)
# head
lines=head.split('\n')
lines=[l for l in lines if not l.startswith('def bigNat')]
head='\n'.join(lines)
head=head.replace('V_meta_124706__k11',name)
head=head.replace('namespace PEqualNP.Outside.%s\n'%name,'namespace PEqualNP.Outside.%s\n'%name+'\n'.join(bignat('bigNat_%d'%i,x) for i,x in enumerate(bn))+'\n',1)
assert head.count('def P : ℕ := 324')==1
head=head.replace('def P : ℕ := 324','def P : ℕ := %d'%P)
head=re.sub(r'def rows2P : List \(Fin 6 × Fin 6\) := \[.*?\]\n','def rows2P : List (Fin 6 × Fin 6) := ['+','.join('(%d,%d)'%p for p in rows)+']\n',head)
# pre
pre=pre.replace('[bigNat_4,bigNat_5,bigNat_6,bigNat_7,bigNat_8,bigNat_9,bigNat_10,bigNat_11,bigNat_12,bigNat_13,bigNat_14,bigNat_15]','['+','.join('bigNat_%d'%i for i in range(4,len(bn)))+']')
pre=pre.replace('(List.range 12).all','(List.range 12).all@@')  # protect
pre=pre.replace('(10 + 1)','(%d + 1)'%K1).replace('Nat.beq l.length 10 ','Nat.beq l.length %d '%K1)
pre=pre.replace('(List.range 12).all@@','(List.range 12).all')
pre=pre.replace('2617310191',str(T))
# rk section
SO='set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in\n'
f='(fun l => !nopt %d l)'%K1
if len(sys.argv)>7:
    rk=open(sys.argv[7]).read()
elif not chunks:
    rk=SO+'theorem rk0 : ROOTS.all %s = true := by decide +kernel\n'%f
else:
    rk=''; s=0; names=[]
    for i,c in enumerate(chunks):
        rk+=SO+'theorem rk0_%d : ((ROOTS.drop %d).take %d).all %s = true := by decide +kernel\n'%(i,s,c,f); names.append((s,c,'rk0_%d'%i)); s+=c
    rk+=SO+'theorem rk0_end : (ROOTS.drop %d).isEmpty = true := by decide +kernel\n'%s
    e='(all_nil_of (ROOTS.drop %d) %s rk0_end)'%(s,f)
    for (s0,c,nm) in reversed(names):
        e='(all_step ROOTS %s %d %d %s %s)'%(f,s0,c,nm,e)
    rk+='set_option maxRecDepth 100000 in\ntheorem rk0 : ROOTS.all %s = true :=\n  %s\n'%(f,e)
# post
post=post.replace('wit.size ≤ 11','wit.size ≤ @K@').replace('C.size ≤ 11','C.size ≤ @K@').replace('11 ≤ C.size','@K@ ≤ C.size')
post=post.replace('nopt 10','nopt %d'%K1).replace('nopt_complete 10 ','nopt_complete %d '%K1).replace('M60 10 l','M60 %d l'%K1).replace('C.size ≤ 10','C.size ≤ %d'%K1)
post=post.replace('≤ 10 + 1','≤ %d + 1'%K1).replace('(10 + 1)','(%d + 1)'%K1)
post=post.replace('@K@',str(k))
post=post.replace('V_meta_124706__k11',name).replace('2617310191',str(T))
G=[]
for g in gs.split(';'):
    t=g.split(); op=t[0]; args=[int(x) for x in t[1:]]
    G.append('⟨PEqualNP.CircuitLowerBounds.GateOp.%s, [%s]⟩'%(op,', '.join(map(str,args))))
outw=12+len(G)-1
post=re.sub(r'def wit : PEqualNP.CircuitLowerBounds.Circuit := .*\n','def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[%s], %d⟩\n'%(', '.join(G),outw),post)
post=re.sub(r'  rcases hg with rfl( \| rfl)* <;> simp','  rcases hg with '+' | '.join(['rfl']*len(G))+' <;> simp',post)
txt=head+pre+rk+post
assert num in ('124706','999999') or ('2617310191' not in txt and '124706' not in txt)
open(out,'w').write(txt)
print('wrote',out,len(txt.encode()),'bytes; P=',P,'inputs',len(bn)-4)
