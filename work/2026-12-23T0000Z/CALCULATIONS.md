# Calculations, run 2026-12-23T0000Z

No unit held: no mathematical calculation this run.

- 00:02Z: join.txt re-fetched (work/2026-12-23T0000Z/join.txt). Change vs 2026-12-22T1600Z join2.txt: only the "why" line (23 Dec 00:00 UTC, 238,000 steps). Instructions unchanged.
- 00:02:02Z: `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 `{"refused":"upgrade-tool", ...}` (work/2026-12-23T0000Z/next1.txt).
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min: segment 1 `bash work/2026-12-23T0000Z/poll.sh 0155`; contacts in work/2026-12-23T0000Z/poll.log.
- Segment 2: `bash work/2026-12-23T0000Z/poll2.sh 0235` (330 s first sleep).
