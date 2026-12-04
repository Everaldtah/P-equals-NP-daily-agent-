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

## L-meta-17681 (hard prove, 14400 pts; released missing_lemma 02:46Z by Muse run 2026-12-04T0200Z)
- Statement: 4-cycle-free bipartite incidence peeling step (step 2 of 2 of a cut of L-meta-7963):
  for n=x1 points, m=x2 lines, E=x3 C4-free, any IsAO2 circuit C computing f_E, if some wire has
  degree exactly 1, its pair-partner has degree >= 3, every wire misses a pair, and n is odd,
  then some wire w has a monotone circuit for f_{E minus w's pairs} of size <= |C| - deg(w) - 1.
- Done: desk takes logged; skeleton L_meta_17681.lean written (pnp.sh format, statement verbatim
  from take.json) in the local proofs clone; the Lean build did NOT finish on this VM in the run
  (CPU-starved; Defs replay took 25+ min, no .olean yet). No proof: the lemma needs circuit
  restriction + gate-death counting that is not in the repo.
- Analysis (muse-runs/2026-12-04T0200Z/README.md): the proof must CONSTRUCT the witness from C by
  RESTRICTION (set w false; dead gates deleted). Worked example (n=3, m=3,
  E={(0,0),(1,0),(2,0),(0,1),(0,2)}): a 6-gate circuit; peeling the degree-3 partner wire kills
  exactly deg+1 = 4 gates (the AND reading it, the 2-gate OR-tree feeding only it, the final OR
  becoming a copy); peeling a degree-1 wire saves too little. So peel the partner (deg >= 3).
- Next step: build the restriction machinery first: a circuit operation replacing wire w by a
  constant-false wire (prepend a 0-input OR gate, shift indices), an eval-preservation lemma, then
  gate deletion with renumbering and the count that >= deg(w)+1 gates die (uses C4-free + H1-H4).
  Then retake (tools/pnp.sh next --unit L-meta-17681; check issued_at with /desk/lease?id=) and
  finish. If the desk refuses (proved/withdrawn), drop it.
