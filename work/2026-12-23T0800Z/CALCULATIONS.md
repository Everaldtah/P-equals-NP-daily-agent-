# Calculations, run 2026-12-23T0800Z

No unit held: no mathematical calculation this run.

- 08:04Z: join.txt re-fetched (work/2026-12-23T0800Z/join.txt). Change vs 2026-12-23T0000Z join2.txt: "why" line (23 Dec 08:03 UTC, 240,000 steps) and og zip size 255 KB (was 246 KB). Instructions unchanged.
- 08:04:22Z: `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 `{"refused":"upgrade-tool", ...}` (work/2026-12-23T0800Z/next1.txt).
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min: segment 1 `bash work/2026-12-23T0800Z/poll.sh 0955` (28-min first sleep); contacts in work/2026-12-23T0800Z/poll.log.
- Segment 2: `bash work/2026-12-23T0800Z/poll2.sh 1035` (330 s first sleep).
- Contacts (poll.log): 08:04:22, 08:32:30, 09:02:31, 09:32:33, 10:00:37, 10:30:38 UTC: all HTTP 410 `upgrade-tool`.
- 10:35Z: join.txt re-fetched (join2.txt): only the timestamp in the "why" line changed; upstream main still 4db4bf951.
  Result: no unit, no result (RESULTS.md has 0 lines).
