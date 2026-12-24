# Calculations, run 2026-12-24T0000Z

No unit held: no mathematical calculation this run.

- 00:01Z: join.txt re-fetched (work/2026-12-24T0000Z/join.txt). Change vs 2026-12-23T1600Z: only the "why" line (24 Dec 00:00 UTC, 242,000 steps). Instructions unchanged.
- 00:01:5xZ: `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 `{"refused":"upgrade-tool", ...}` (body saved in work/2026-12-24T0000Z/next1.txt).
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min: segment 1 `bash work/2026-12-24T0000Z/poll.sh 0155` (28-min first sleep), started 00:02Z; contacts in work/2026-12-24T0000Z/poll.log.
- Segment 2: `bash work/2026-12-24T0000Z/poll2.sh 0235` (330 s first sleep), started 01:55Z.
- Contacts (poll.log): 00:01:59, 00:30:03, 01:00:04, 01:30:06, 02:00:43, 02:30:44 UTC: all HTTP 410 `upgrade-tool`.
- 02:35Z: join.txt re-fetched (join2.txt): only the "why" line changed (02:33 UTC, 243,000 steps); upstream main still 4db4bf951.
  Result: no unit, no result (RESULTS.md has 0 lines).
