# Carry-over

Units a run paused on, for the next run to continue (AGENT.md, Continuing in the next run).

## L-meta-125445 (hard value, any-NOT 6x6, 11715 pts at lease time; paused by run 2026-12-03T1600Z)
- Statement: "Six-by-six table 15462172515 needs exactly VALUE AND/OR/NOT gates of fan-in at most two, each reading
  earlier wires, on one active row and column" (value_max 16, monotone 16).
- Done: lower bound 13 is certifiable: work/2026-12-03T1600Z/125445/plans12.json (tools/v6b/plans.py 15462172515 12:
  49 roots, 0 fails, 3079 nodes). Old engine: no 12-gate circuit.
- Missing: a 13-gate AND/OR/NOT circuit. Unfinished searches (all killed at the pause): promise_sat any-NOT S=13 kissat
  (~70 min), tools/v6b/rep_sat.py S=13 (kissat, SEED=1 ~60 min; OUTOP=0 SEED=2 ~40 min), tools/v6b/topo_sat.py with the
  114 harvested 13-gate shapes (none fits), FREE=3 and HS=12 variants (all unfinished after 30-60 min; see CALCULATIONS.md).
- Next step: take it back (`tools/pnp.sh next --unit L-meta-125445`), run 13-gate SATs on all 4 cores from the first
  minute; if SAT: `tools/v6b/fin6.sh L-meta-125445 <fork>/lean/PEqualNP/Outside/V_meta_125233__k13.lean
  work/2026-12-03T1600Z/125445/plans12.json 13 "<gates>" <dir>` (gen + value + check + submit). If 13 is UNSAT the value
  is >= 14 and K=13 plans (~280k mirror nodes) are too slow: drop it.

## L-meta-125394 (hard value, any-NOT 6x6, 10515 pts; paused 18:30Z by run 2026-12-03T1600Z)
- Statement: "Six-by-six table 11026188092 needs exactly VALUE AND/OR/NOT gates of fan-in at most two, each reading
  earlier wires, on one active row and column" (value_max 16).
- Done: 13 certifiable (work/2026-12-03T1600Z/125394/plans12.json, 0 fails, 3179 nodes); harvested shapes don't fit.
- Missing: a 13-gate circuit (only 8 min of rep_sat S=12/13 so far). Same next step as 125445 (fin6.sh with
  the any-NOT template V_meta_125233__k13.lean).
