#!/usr/bin/env python3
"""Refute units 'Relation N on n classes differs from the set of 0/1 points of its hull modulo k'
(statement: ¬ (let ... rel = hull k rel)).  Usage: hull_auto.py <skeleton.lean> <out.lean>
Finds a,b,d in rel and x not in rel with a+b-d = x (mod k) coordinatewise; writes a proof in the
format of the merged L_lib_5176.lean (statement copied verbatim from the skeleton)."""
import re, sys, itertools
skel, out = sys.argv[1], sys.argv[2]
src = open(skel).read()
m = re.search(r'theorem (PEqualNP\.Outside\.(\S+)) :', src); full, short = m.group(1), m.group(2)
stmt = src[m.end():src.rindex(':= by')].strip()
n = int(re.search(r'Fin (\d+) → Bool', stmt).group(1))
k = int(re.search(r'rel = hull (\d+) rel', stmt).group(1))
fm = re.search(r'let rel : Finset \(Fin \d+ → Bool\) :=\s*(Finset\.univ\.filter \(fun p => .*?\))\s*\n\s*rel = hull', stmt, re.S)
filt = fm.group(1)
sm = re.search(r'\(\{([\d, ]*)\} : Finset Nat\) ↔ (.*?)\)\)$', filt.strip(), re.S)
S = set(int(t) for t in sm.group(1).split(',') if t.strip())
rhs = sm.group(2).strip()
# evaluate rhs: forms like '(0 : Nat) = 1' or '(0 : Nat) = 0'
rm = re.fullmatch(r'\((\d+) : Nat\) = (\d+)', rhs); assert rm, rhs
rv = int(rm.group(1)) == int(rm.group(2))
pts = [tuple((v >> i) & 1 for i in range(n)) for v in range(2 ** n)]
inR = {p: ((sum(b << i for i, b in enumerate(p)) in S) == rv) for p in pts}
R = [p for p in pts if inR[p]]
found = None
for a in R:
    for b in R:
        for d in R:
            x = tuple((a[i] + b[i] - d[i]) % k for i in range(n))
            if all(c in (0, 1) for c in x) and not inR[x]:
                found = (a, b, d, x); break
        if found: break
    if found: break
if not found:
    print('NO TRIPLE'); sys.exit(1)
def lp(p): return '![' + ', '.join('true' if c else 'false' for c in p) + ']'
a, b, d, x = found
print('k', k, 'n', n, '|R|', len(R), 'a b d x', a, b, d, x)
ns = 'PEqualNP.Outside.' + short
txt = f'''import Mathlib
import PEqualNP.Defs

namespace {ns}

abbrev Pt (n : ℕ) := Fin n → Bool

def bitval (k : ℕ) (v : Bool) : ZMod k := if v then 1 else 0

noncomputable def Hull (k : ℕ) {{n : ℕ}} (R : Finset (Pt n)) : Finset (Pt n) :=
  @Finset.filter (Pt n) (fun x => ∃ c : Pt n → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bitval k (p i)) = bitval k (x i))
    (fun p => Classical.propDecidable _) Finset.univ

theorem outside (k : ℕ) {{n : ℕ}} (R : Finset (Pt n)) (a b d x : Pt n)
    (ha : a ∈ R) (hb : b ∈ R) (hd : d ∈ R) (hx : x ∉ R)
    (aff : ∀ i, bitval k (a i) + bitval k (b i) - bitval k (d i) = bitval k (x i)) :
    Hull k R ≠ R := by
  classical
  intro eq
  apply hx
  rw [← eq]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  let w (t p : Pt n) : ZMod k := if p = t then 1 else 0
  have sumw (t : Pt n) (ht : t ∈ R) : (∑ p ∈ R, w t p) = 1 := by
    simp [w, ht]
  have moment (t : Pt n) (ht : t ∈ R) (i : Fin n) :
      (∑ p ∈ R, w t p * bitval k (p i)) = bitval k (t i) := by
    simp [w, ite_mul, ht]
  refine ⟨fun p => w a p + w b p - w d p, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sumw a ha, sumw b hb, sumw d hd]
    ring
  · intro i
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, moment a ha i, moment b hb i, moment d hd i]
    exact aff i

def givenRelation : Finset (Pt {n}) :=
  {filt}

def pointA : Pt {n} := {lp(a)}
def pointB : Pt {n} := {lp(b)}
def pointD : Pt {n} := {lp(d)}
def pointX : Pt {n} := {lp(x)}

end {ns}

open {ns} in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem {full} : {stmt} := by
  intro h
  exact outside {k} givenRelation pointA pointB pointD pointX (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) h.symm
'''
open(out, 'w').write(txt)
print('wrote', out)
