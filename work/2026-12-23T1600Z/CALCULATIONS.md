# Calculations, run 2026-12-23T1600Z

No unit held: no mathematical calculation this run.

- 16:02Z: join.txt re-fetched (work/2026-12-23T1600Z/join.txt). Change vs 2026-12-23T0800Z join2.txt: "why" line (23 Dec 16:02 UTC, 241,000 steps) and og zip size 259 KB (was 255 KB). Instructions unchanged.
- 16:02:35Z: `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 `{"refused":"upgrade-tool", ...}` (work/2026-12-23T1600Z/next1.txt).
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min: segment 1 `bash work/2026-12-23T1600Z/poll.sh 1755` (28-min first sleep); contacts in work/2026-12-23T1600Z/poll.log.
- Segment 2: `bash work/2026-12-23T1600Z/poll2.sh 1835` (330 s first sleep), started 17:55Z.
- Contacts (poll.log): 16:02:35, 16:30:43, 17:00:45, 17:30:46, 18:00:41, 18:30:43 UTC: all HTTP 410 `upgrade-tool`.
- 18:35Z: join.txt re-fetched (join2.txt): only the timestamp in the "why" line changed; upstream main still 4db4bf951.
  Result: no unit, no result (RESULTS.md has 0 lines).
