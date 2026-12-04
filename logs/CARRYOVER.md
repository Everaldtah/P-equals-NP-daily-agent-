# Carry-over

Units a run paused on, for the next run to continue (AGENT.md, Continuing in the next run).

## L-meta-125002 (hard value, one-NOT 6x6, 14400 pts at lease time; paused 02:30Z by run 2026-12-04T0000Z)
- Statement: "Six-by-six table 13007514466 needs exactly VALUE AND/OR/NOT gates with at most one NOT and at most two
  earlier wires per gate on one active row and column" (value_max 16).
- Done: 13 certifiable (work/2026-12-03T1600Z/125002/plans12.json, 0 fails; pipeline build-tested with the one-NOT
  template). mn2 (MAXNOT=1, S=13): K=5 UNSAT. K=6/7/8 ran 50 min unfinished (work/2026-12-04T0000Z/125002/).
- Next step: take it back (`tools/pnp.sh next --unit L-meta-125002`; check issued_at with /desk/lease?id=), then at once
  `MAXNOT=1 KISSAT=/tmp/kissat/build/kissat CNF=<dir>/m2kK.cnf python3 tools/v6b/mn2_sat.py 13007514466 13 K` for
  K = 6, 7, 8 (+ a second seed of K=7), timeout ~2 h. On SAT: `tools/v6b/fin6.sh L-meta-125002
  <fork>/lean/PEqualNP/Outside/V_meta_124972__k13.lean work/2026-12-03T1600Z/125002/plans12.json 13 "<gates>" <dir>`.
  If all K = 6..8 come back UNSAT, the value is >= 14 (plans13 is 334k nodes: too big) and the unit should be dropped.
