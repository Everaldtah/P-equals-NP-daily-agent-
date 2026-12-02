# v6file_free.py UNIT_NUM T k "op a b;..." out.lean [chunks] [plan.txt]
# Like v6file.py, but for the value template WITHOUT the notCount clause (AND/OR/NOT gates, any number of NOTs).
# The lower-bound core (NT = true) already allows NOT at every gate; only the final theorem changes.
import sys,os,subprocess,re
D=os.path.dirname(os.path.abspath(__file__))
subprocess.run([sys.executable,D+'/v6file.py']+sys.argv[1:],check=True)
num,T,k,out=sys.argv[1],sys.argv[2],int(sys.argv[3]),sys.argv[5]
name='V_meta_%s__k%d'%(num,k); ns='PEqualNP.Outside.'+name
txt=open(out).read()
i=txt.index('theorem %s : (∃'%ns)
tb='PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit %s (6 * i.val + j.val)) C'%T
final='''theorem %s : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ %d ∧
  %s) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  %s →
  %d ≤ C.size) :=
  ⟨⟨%s.wit, %s.wit_basis, %s.wit_back, %s.wit_size, %s.wit_rep⟩,
    fun C h1 h2 h3 => Nat.succ_le_of_lt (Nat.lt_of_not_le fun h => %s.no_smaller ⟨C, h1, h2, h, h3⟩)⟩
'''%(ns,k,tb,tb,k,ns,ns,ns,ns,ns,ns)
txt=txt[:i]+final
# the witness may have several NOTs: drop wit_nots
txt=txt.replace('theorem wit_nots : PEqualNP.NotBracket.notCount wit ≤ 1 := by\n  decide +kernel\n\n','')
assert 'wit_nots' not in txt
open(out,'w').write(txt); print('free-NOT final theorem written', len(txt.encode()), 'bytes')
