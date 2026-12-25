# Calculations, run 2026-12-25T0800Z

No unit held: no mathematical calculation this run.

- 08:02Z: join.txt re-fetched (work/2026-12-25T0800Z/join.txt). Change vs 2026-12-25T0000Z: only the "why" line (25 Dec 08:01 UTC, 246,000 steps) and og zip size (269 KB). Instructions unchanged.
- 08:02:36Z: `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 `{"refused":"upgrade-tool", ...}` (desk1.txt).
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min: segment 1 `bash work/2026-12-25T0800Z/poll.sh 0955` (1640 s first sleep), started 08:03Z; contacts in poll.log.
- Segment 2: `bash work/2026-12-25T0800Z/poll2.sh 1035` (330 s first sleep), started 09:55Z.
- Contacts (poll.log): 08:02:36, 08:30:12, 09:00:14, 09:30:15, 10:00:41, 10:30:43 UTC: all HTTP 410 `upgrade-tool`.
- 10:35Z: join.txt re-fetched (join2.txt): only the "why" timestamp (10:34 UTC) changed; upstream main still 4db4bf951.
  Result: no unit, no result (RESULTS.md has 0 lines).
