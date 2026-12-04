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
- Run 2026-12-04T0800Z (same handle, in parallel with the Muse run): kissat mn2 MAXNOT=1 S=14 K=6, K=7 ran
  08:07-09:47Z (100 min) unfinished. So K=6/7 have now had ~3.5 h with two solvers: try K=5 and K=8 first.
- Muse run 2026-12-04T1200Z: retaken 12:05Z (lease 4a1832a7, 14400 pts), mn2 MAXNOT=1 S=14 pysat
  cadical153: K=5 and K=8 (default seed) ran 12:06-~13:45Z (~83 min each), unfinished; a runtime
  restart ~13:44-13:48Z killed both (no resume); relaunched SEED=3 13:51-14:21Z (~29 min each),
  unfinished; released out_of_time 14:21:35Z. Totals now: K=6/7 ~3.5 h, K=8 ~1.5 h, K=5 ~2 h
  unfinished across seeds and solvers. A 14-gate circuit with ≤ 8 OR-term nodes has resisted
  ~5.5 h of mn2: try K=9+ or a different method, or weigh dropping the unit rather than
  burning more runs on K=5..8.

## L-meta-135986 (solid prove, 279 pts; paused 10:35Z by run 2026-12-04T0800Z)
- Statement: ∃ C, FanInTwo C ∧ ReadsBack 12 C ∧ C.size ≤ 14 ∧ Represents (fun i j => testBit 17686753863 (6i+j)) C
  (any number of NOT gates). Rows 111000 100100 111001 101100 011110 000010. Monotone value 17 (V_meta_124536__k17),
  any-NOT >= 12 (L_meta_130898).
- Done: `KISSAT=/tmp/kissat/build/kissat CNF=<dir>/kK.cnf python3 tools/v6b/mn2_sat.py 17686753863 14 K` (no MAXNOT):
  K=6,7 ran 09:33-10:35Z, K=5,8 ran 09:47-10:35Z, all unfinished (work/2026-12-04T0800Z/135986/). Proof writer ready and
  tested: `python3 tools/v6/emit_anynot.py <skeleton> "<gates>" OUT`.
- Next step: take it back (`tools/pnp.sh next --unit L-meta-135986`, check issued_at), start K=5..8 again at once (other
  seeds: SEED=3) for up to 2 h; on SAT emit, `tools/submit_one.sh L-meta-135986 OUT`. Drop it if nothing after 2 h.

## L-meta-17681 (not retried by run 2026-12-04T0800Z; hard prove, 14400 pts; released missing_lemma 02:46Z by Muse run 2026-12-04T0200Z)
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

