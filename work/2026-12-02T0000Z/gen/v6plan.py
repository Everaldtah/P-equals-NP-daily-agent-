# v6plan.py T K1 budget out.txt : write the rk-theorem section (chunked kernel search) for the V_meta template
import sys,os
from vnsearch import S
T,K1,B,out=int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
s=S(T,os.environ.get('NT','1')=='1')
SO='set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in\n'
SR='set_option maxRecDepth 100000 in\n'
txt=[]; ctr=[0]
def cost(n,ws):
    s.cnt=0; v=s.nopt(n,ws); assert not v, 'live!'; return s.cnt
def f(n): return '(fun l => !nopt %d l)'%n
def plan(X,n,items,name):
    # proves  X.all (fun l => !nopt n l) = true  as theorem `name`
    parts=[]; i=0; k=0
    while i<len(items):
        ws,c=items[i]
        if c>B and n>=3 and ws!=[s.M60]:
            L='((%s.drop %d).take 1)'%(X,i); nm='%s_%d'%(name,k); k+=1
            ch=s.kidsL(n-1,ws); E='(expand %d %s)'%(n-1,L)
            sub='rk%d'%(ctr[0]+1); ctr[0]+=1
            plan(E,n-1,[(w,cost(n-1,w)) for w in ch],sub)
            txt.append(SO+'theorem %s_g : %s.all (fun ws => !(ws == [M60])) = true := by decide +kernel\n'%(nm,L))
            txt.append(SR+'theorem %s : %s.all %s = true :=\n  expand_refute %d %s %s_g %s\n'%(nm,L,f(n),n-2,L,nm,sub))
            parts.append((i,1,nm)); i+=1; continue
        j=i; tot=0
        while j<len(items) and (j==i or tot+items[j][1]<=B) and not (items[j][1]>B and n>=3 and items[j][0]!=[s.M60]):
            tot+=items[j][1]; j+=1
        nm='%s_%d'%(name,k); k+=1
        txt.append(SO+'theorem %s : ((%s.drop %d).take %d).all %s = true := by decide +kernel\n'%(nm,X,i,j-i,f(n)))
        parts.append((i,j-i,nm)); i=j
    txt.append(SO+'theorem %s_end : (%s.drop %d).isEmpty = true := by decide +kernel\n'%(name,X,len(items)))
    e='(all_nil_of (%s.drop %d) %s %s_end)'%(X,len(items),f(n),name)
    for (a,c,nm) in reversed(parts): e='(all_step %s %s %d %d %s %s)'%(X,f(n),a,c,nm,e)
    txt.append(SR+'theorem %s : %s.all %s = true :=\n  %s\n'%(name,X,f(n),e))
R=s.roots(K1)
items=[(ws,cost(K1,ws)) for ws in R]
print('roots',len(R),'nodes',sum(c for _,c in items))
plan('ROOTS',K1,items,'rk0')
open(out,'w').write(''.join(txt)); print('decls',len(txt),'bytes',len(''.join(txt)))
