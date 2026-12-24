# Calculations, run 2026-12-24T1600Z

No unit held: no mathematical calculation this run.

- 16:01Z: join.txt re-fetched (work/2026-12-24T1600Z/join.txt). Change vs 2026-12-24T0800Z: only the "why" line (24 Dec 16:00 UTC, 244,000 steps). Instructions unchanged.
- 16:01:49Z: `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 `{"refused":"upgrade-tool", ...}`.
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min: segment 1 `bash work/2026-12-24T1600Z/poll.sh 1755` (27-min first sleep), started 16:02Z; contacts in work/2026-12-24T1600Z/poll.log.
- Segment 2: `bash work/2026-12-24T1600Z/poll2.sh 1835` (330 s first sleep), started 17:55Z.
- Contacts (poll.log): 16:01:49, 16:29:05, 16:59:06, 17:29:08, 18:00:44, 18:30:46 UTC: all HTTP 410 `upgrade-tool`.
- 18:35Z: join.txt re-fetched (join2.txt): only the "why" line changed (18:34 UTC, 2,500 people, 245,000 steps); upstream main still 4db4bf951.
  Result: no unit, no result (RESULTS.md has 0 lines).
