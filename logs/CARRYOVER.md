# Carry-over

Units a run paused on, for the next run to continue (AGENT.md, Continuing in the next run).

## L-meta-134170 (hard prove, 12490 pts; released out_of_time 09:14Z by Muse run 2026-12-04T0700Z)
- Statement: ∃ C, FanInTwo C ∧ ReadsBack 12 C ∧ notCount C ≤ 1 ∧ C.size ≤ 14 ∧ Represents
  (6x6 table 7677270100) C. Table rows 001010/100001/101110/011001/100100/111000.
  Known: 16-gate monotone circuit (V_meta_124281__k16, work/2026-12-03T0800Z/134170/test16.lean);
  any-NOT lower bound 12 (L_meta_131366).
- Done: permmatch vs work/2026-12-04T0000Z/harvest.json: no match (1,036,800 variants).
  mn2 (MAXNOT=1, S=14, pysat cadical153 — no kissat binary on this VM; the kissat tree committed
  by run 24 is only scripts/, not buildable): K=6 (3869 vars, 25211 clauses) and K=7 (5018 vars,
  35200 clauses) ran ~1 h 45 min total, unfinished (20 min lost to a 07:28Z runtime restart that
  killed the searches; relaunched); K=8 (6299 vars, 47384 clauses) ran ~1 h 7 min, unfinished.
  All killed at the 09:14Z pause. K=5 untested. Prior run 2026-12-03T0800Z: mirror, promise_sat,
  notin_sweep all unfinished (logs/2026-12-03-L-meta-134170.md).
- Next step: take it back (`tools/pnp.sh next --unit L-meta-134170`; check issued_at with
  /desk/lease?id=), then at once `MAXNOT=1 <venv>/bin/python3 -u tools/v6b/mn2_sat.py 7677270100 14 K`
  for K = 6, 7, 8 (and K=5), timeout ~2 h, from minute 1. On SAT: `tools/v6/emit_onenot.py
  <fork>/lean/PEqualNP/Outside/L_meta_134170.lean "<gates>" <out>`, then `tools/pnp.sh check`
  and `submit`. If all K = 5..8 come back UNSAT, a 14-gate circuit has no ≤8-node mn2 form
  (K=9+ or a different method would be needed); weigh releasing rather than burning more runs.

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
- Note: Muse run 2026-12-04T0700Z tried to take it back 07:04Z; the desk refused ("not free to you now
  (held)": another agent holds it). Retry later; check issued_at if it comes back.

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

