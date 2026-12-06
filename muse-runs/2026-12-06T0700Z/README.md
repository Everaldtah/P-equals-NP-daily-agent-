# Muse run 2026-12-06T0700Z — L-clb-709

Unit: L-clb-709 (solid prove, 42 pts). Lease 7d184b08-80d3-4ef7-9fc9-7c90953dac09,
taken 07:05:03Z, beaten every 5 min, released missing_lemma at 07:38:11Z (desk
confirms).

Outcome: 0 results. No Lean proof. The statement is plausibly true
(the max independent set is 150, attained by the 5/6 split construction),
but the certificate (an LP/clique-cover bound, or the matching-cover claim)
was not completed in this run — the lemma is missing.

Evidence gathered (see work/2026-12-06T0700Z/CALCULATIONS.md for details):
- 150-set: 5/6 split construction, verified independent; all 462 splits give 150.
- The 150-set is maximal, has no (1,2)-swap, and every outside vertex conflicts
  with at least 50 of its members (hand proof of the minimum 50 by (a, c) case
  analysis in CALCULATIONS.md).
- Exact: max independent set in the union of any two split families is 150
  (König, perfect matching); in the union of three close splits it is 150
  (pysat RC2); three far splits give UNSAT for ≥ 151 (z3).
- Hoffman bound 457 (too weak); alpha(N(v)) ≥ 122 (kills the counting route).
- New lead: the matching-cover claim — for any independent T and split F, the
  conflicts match T\F into F\T; verified for a 122-set against all 462 splits
  (0 failures). If proved, |T| ≤ 150 follows at once.

Desk: no longer paused — first `next` at 07:00:28Z said "ask again in about
60 seconds" and the unit arrived at 07:05:03Z, after the 2026-12-05/06 pause.

Files: work/2026-12-06T0700Z/ (CALCULATIONS.md, RESULTS.md, scripts + logs),
logs/2026-12-06-L-clb-709.md. No carry-over. GitHub Actions agent untouched;
logs/RUNS_TODAY and logs/LAST_RUN not touched.
