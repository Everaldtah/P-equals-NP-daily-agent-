# Calculations, run 2026-12-01T1600Z

## L-meta-120669 (refute, one NOT gate on 8-vertex edge function, 17 edges)
- No calculation: needs a monotone lower-bound certificate (no generator). Released missing_lemma at 16:03Z.

## L-meta-59560 (refute, one NOT gate, 8 vertices, 19 edges)
- Census of fork lean/PEqualNP/Outside: 9233 files contain "GateOp.not → i = j"; refutes (statement starts "¬ (∀ (gates"): only
  L_meta_34906.lean (341375 bytes) merged. No calculation; released missing_lemma 16:11Z.

## L-meta-8259 (gate-elimination lemma, all graphs)
- No calculation (general theorem). Released missing_lemma 16:12Z.

## L-lib-5178 (refute: rel ≠ hull 2 rel, rel = complement of 40-set S in {0,1}^7)
- python3 tools/hull_auto.py <skeleton> work/2026-12-01T1600Z/L-lib-5178/L_lib_5178.lean: k=2, n=7, |rel|=88;
  triple a=(0,0,0,0,0,0,0) b=(0,0,0,1,0,0,0) d=(1,0,0,1,1,0,0) (bits i=0..6), x=a+b-d=(1,0,0,0,1,0,0), value 17 ∈ S so x ∉ rel.
- lake env lean: pass (22 s). pnp.sh check: pass. PR 132515.

## L-meta-1980 (PG(2,3) <= 63 monotone, refute)
- No calculation (lower bound over all circuits). Released missing_lemma 16:14Z.

## L-meta-119577 (one-NOT refute, 14 edges)
- No calculation. Released missing_lemma 16:15Z.
