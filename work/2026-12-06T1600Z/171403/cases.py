# test L-meta-171403 claims on small cases: exact size of f xor g vs claimed formula
import subprocess, sys, itertools
def tt(n, fn):
    T=0
    for k in range(1<<n):
        x=[(k>>i)&1 for i in range(n)]
        if fn(x): T|=1<<k
    return T
maj=lambda a,b,c:(a&b)|(a&c)|(b&c)
cases=[
 ('x0^x1',2,lambda x:x[0]^x[1],4),
 ('(x0&x1)^x2',3,lambda x:(x[0]&x[1])^x[2],5),
 ('(x0&~x1)^x2',3,lambda x:(x[0]&(1-x[1]))^x[2],6),
 ('(x0|x1)^x2',3,lambda x:(x[0]|x[1])^x[2],5),
 ('(x0&x1)^(x2&x3)',4,lambda x:(x[0]&x[1])^(x[2]&x[3]),6),
 ('(x0&x1)^(x2|x3)',4,lambda x:(x[0]&x[1])^(x[2]|x[3]),6),
 ('(x0&~x1)^(x2&~x3)',4,lambda x:(x[0]&(1-x[1]))^(x[2]&(1-x[3])),8),
 ('maj(x0,x1,x2)^x3',4,lambda x:maj(x[0],x[1],x[2])^x[3],8),
 ('maj(x0,x1,~x2)^x3',4,lambda x:maj(x[0],x[1],1-x[2])^x[3],9),
 ('(x0&~x1&x2)^x3',4,lambda x:(x[0]&(1-x[1])&x[2])^x[3],7),
]
for name,n,fn,claim in cases:
    T=tt(n,fn)
    r=subprocess.run(['python3','tools/tt_exact.py',str(n),str(T),str(claim-1)],env=dict(__import__('os').environ,MONO='0'),capture_output=True,text=True,timeout=600)
    print(name,'T=',T,'claim',claim,'S=claim-1:',r.stdout.strip()[:120] or r.stderr[-200:],flush=True)
