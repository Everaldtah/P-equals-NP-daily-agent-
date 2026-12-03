# Carry-over

Units a run paused on, for the next run to continue (AGENT.md, Continuing in the next run).

## L-meta-127300 (hard value, 223 pts) — paused by run 2026-12-03T0000Z
- Statement: least k with HasCircuitSize 6 f k ∧ ∀ t, HasCircuitSize 6 f t → k ≤ t, f = testBit 18392193170969391870
  (tableIndex x); AND/OR/NOT fan-in 2, NOT counted. Desk upper bound 14.
- Done: value >= 12 is CERTIFIABLE: gate elimination two on x0 -> both 5-input restrictions >= 10 via the 4-input leaf
  53563 (exact 9), all leaves by tools/ge/pbgen.py (GE_PB=1 gefile.py). x0=1 restriction needs 11 (PB), so FAN1 0:and is sound at S=12.
- Missing: a 12-gate circuit. Searched without success: cadical (24 min), kissat no FAN1 (38 min), kissat FAN1 0:and
  (01:28-02:25Z), CGP (50 min). Work files: work/2026-12-03T0000Z/127300/.
- Next step: build kissat (/tmp), run
  `cd $WORK && KISSAT=/tmp/kissat/build/kissat FAN1=0:and python3 -u tools/ge/synth.py 6 18392193170969391870 12`
  for 1-2 h (plus cgp.py seeds). If SAT: `tools/ge/finish.sh L-meta-127300 18392193170969391870 12 \"<gates>\" $WORK/127300f`.
  If UNSAT: value >= 13, not certifiable (needs 5-input leaves of 11 = 3 MB): drop.

## L-meta-913 (solid prove, 47 pts) — paused by Muse run 2026-12-03T0200Z
- Statement: some list of at most 38 AND/OR gates (fan-in <= 2) is right on all 13 line-ORs of PG(2,3) at inputs with >= 9 true points. Lines are ({0,1,3,9} + w) mod 13. File lean/PEqualNP/Outside/L_meta_913.lean.
- Done: 39-gate baseline verified (3 OR gates per line); weight-9 rows (715) suffice for monotone circuits. Structural result: a 3-gate subcircuit for a line-OR must be an all-OR tree over the line's points, and pairs/triples of collinear points lie on exactly one line, so no gate can be shared between two lines' minimal subcircuits (Case A impossible). CEGAR exact synthesis (Cadical) converged toward a circuit: batch=50 run reached 9 violated rows at iter 6 (272 rows enforced); batch=100 run plateaued at 36-37 violated rows. Order-2 analogue (G=13 vs plain 14) undecided by Cadical (600 s) and Kissat (~40 min). Truth of the statement is UNKNOWN; do not release as statement_seems_false on this evidence alone.
- Next step: resume the CEGAR exact synthesis. Scripts + state are in the Muse run directory (workspace/goals/p-np-daily-work/hidden_files/muse-runs/2026-12-03T0200Z/: synth_pg.py, cegar_pg.py, cegar_state.txt with the latest row set + candidate). Restart the batch=50 CEGAR with state-saving and let it run to a decision (0 violations = a 38-gate circuit to submit; UNSAT = release statement_seems_false). If a circuit is found, write the Lean file with the explicit gate list + outputs and check it with lake env lean in the proofs fork (PEqualNP.Defs is built), then PR from Everaldtah/pequalnp-proofs to open-goat/pequalnp-proofs. Lease released as out_of_time 2026-12-03T03:46Z; re-take via `next --unit L-meta-913` after an hour.
