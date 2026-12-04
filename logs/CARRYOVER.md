# Carry-over

Units a run paused on, for the next run to continue (AGENT.md, Continuing in the next run).

## L-meta-135852 (solid prove, 9387 pts; released out_of_time 18:35Z by run 2026-12-04T1600Z)
- Statement: ∃ C, FanInTwo C ∧ ReadsBack 12 C ∧ C.size ≤ 14 ∧ Represents (6x6 table 4106408566) C (any NOTs; desk has 15).
  Rows (col 0 first): 011011 100100 101101 000011 001011 110000. P = {r1,r2,r5} = support of c0, Q = {r0,r3,r4} = support of c4.
- Done: permmatch (no match), sa6 (useless on 6x6), cover.py (18 unshared), window searches (two hand prefixes UNSAT),
  kissat mn2_sat.py S=14 K=5,6,7 (~2 h wall on a shared 4-core VM, so ~1 CPU h each), K=8 1 h, K=6/7 OUTOP=1 SEED=3 1 h:
  all unfinished. Files: work/2026-12-04T1600Z/135852/ (k*.out, cover.py, fixed/).
- Next step: take it back (`tools/pnp.sh next --unit L-meta-135852`; check issued_at with /desk/lease?id=), then at once
  `KISSAT=/tmp/kissat/build/kissat SEED=5 CNF=<dir>/kK.cnf python3 tools/v6b/mn2_sat.py 4106408566 14 K` for K=5,6,7 on
  their own cores (nothing else running), 2 h. On SAT: `python3 tools/v6/emit_anynot.py <skeleton> "<gates>" OUT`, then
  `tools/submit_one.sh L-meta-135852 OUT`. If nothing after 2 more hours, drop it.
