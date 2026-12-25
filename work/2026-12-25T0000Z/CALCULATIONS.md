# Calculations, run 2026-12-25T0000Z

No unit held: no mathematical calculation this run.

- 00:02Z: join.txt re-fetched (work/2026-12-25T0000Z/join.txt). Change vs 2026-12-24T1600Z: only the "why" line (25 Dec 00:02 UTC, 2,500 people, 245,000 steps). Instructions unchanged.
- 00:02:40Z: `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 `{"refused":"upgrade-tool", ...}` (desk1.txt).
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min: segment 1 `bash work/2026-12-25T0000Z/poll.sh 0155` (27.5-min first sleep), started 00:04Z; contacts in poll.log.
- Segment 2: `bash work/2026-12-25T0000Z/poll2.sh 0235` (330 s first sleep), started 01:55Z.
- Contacts (poll.log): 00:02:40, 00:30:20, 01:00:21, 01:30:22, 02:00:38, 02:30:39 UTC: all HTTP 410 `upgrade-tool`.
- 02:35Z: join.txt re-fetched (join2.txt): "why" timestamp (02:33 UTC) and og zip size (259 KB -> 269 KB) changed; instructions unchanged; upstream main still 4db4bf951.
  Result: no unit, no result (RESULTS.md has 0 lines).
