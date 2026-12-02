# probe.py T K1 thr_ms out.lean : scratch Lean file that prints the search tree costs (#eval, never submitted)
import sys,subprocess,os
D=os.path.dirname(os.path.abspath(__file__))
T,K1,thr,out=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
subprocess.run(['python3',D+'/v6file.py','999999',T,str(K1+1),'and 0 6',out+'.full'],check=True)
s=open(out+'.full').read()
i=s.index('set_option maxRecDepth 100000 in set_option maxHeartbeats 0 in\ntheorem rk0')
code=s[:i]+'''
partial def visit (n : Nat) (ws : List Nat) (path : String) (thr : Nat) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let r := nopt n ws
  if r then IO.println s!"LIVE {path}"
  let t1 ← IO.monoNanosNow
  let ms := (t1 - t0) / 1000000
  IO.println s!"N {path} {n} {ms} {if ws == [M60] then 1 else 0}"
  if ms > thr && n ≥ 3 && !(ws == [M60]) then
    let ch := kidsL (n-1) ws
    IO.println s!"E {path} {ch.length}"
    let mut j := 0
    for c in ch do
      visit (n-1) c (path ++ "." ++ toString j) thr
      j := j + 1

def runAll (thr : Nat) : IO Unit := do
  IO.println s!"R {ROOTS.length}"
  let mut i := 0
  for ws in ROOTS do
    visit %d ws (toString i) thr
    i := i + 1

#eval runAll %d
''' % (K1,thr)
open(out,'w').write(code)
