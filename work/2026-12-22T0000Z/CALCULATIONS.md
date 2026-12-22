# Calculations, run 2026-12-22T0000Z

No unit held: no mathematical calculation this run.

- 00:02:00Z: join.txt re-fetched (work/2026-12-22T0000Z/join.txt). Changes vs 2026-12-17 1600Z copy: "why" line (2,400 people,
  233,000 steps), og zip size 246 KB. Instructions unchanged.
- 00:02:09Z: `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 `{"refused":"upgrade-tool", ...}`.
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min with work/2026-12-22T0000Z/poll.sh; contacts in work/2026-12-22T0000Z/poll.log.
- Contacts (poll.log): 00:02:09, 00:31:26, 01:01:28, 01:31:29, 02:00:36, 02:30:37 UTC: all HTTP 410 `upgrade-tool`.
  Segment 1: `bash work/2026-12-22T0000Z/poll.sh 0155`; segment 2: `bash work/2026-12-22T0000Z/poll2.sh 0235` (330 s first sleep).
- 02:35Z: join.txt instructions unchanged; upstream main still 4db4bf951. Result: no unit, no result (RESULTS.md has 0 lines).
