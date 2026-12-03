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
  for 1-2 h (plus cgp.py seeds). If SAT: `tools/ge/finish.sh L-meta-127300 18392193170969391870 12 "<gates>" $WORK/127300f`.
  If UNSAT: value >= 13, not certifiable (needs 5-input leaves of 11 = 3 MB): drop.

## L-meta-127826 (hard value, 140 pts) — paused by run 2026-12-03T0000Z
- Statement: as above with table 1528258993311474272 (desk upper bound 14).
- Done: 11 is certifiable (two on x2 -> 5-input restrictions >= 9 via 4-input leaves 23880, 5910 of exact 8). FAN1 3:or
  sound at S=11 (x3=0 restriction needs exactly 10). No other restriction needs 10, so 12 would NOT be certifiable.
- Missing: an 11-gate circuit. kissat no FAN1 (41 min), kissat FAN1 3:or (01:32-02:25Z), CGP (50 min): none.
- Next step: `KISSAT=/tmp/kissat/build/kissat FAN1=3:or python3 -u tools/ge/synth.py 6 1528258993311474272 11`;
  SAT -> finish.sh L-meta-127826 1528258993311474272 11 "<gates>" $WORK/127826f; UNSAT -> drop.
