# Calculations, run 2026-12-24T0800Z

No unit held: no mathematical calculation this run.

- 08:01Z: join.txt re-fetched (work/2026-12-24T0800Z/join.txt). Change vs 2026-12-24T0000Z: only the "why" line (24 Dec 08:00 UTC, 244,000 steps). Instructions unchanged.
- 08:01:50Z: `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 `{"refused":"upgrade-tool", ...}`.
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min: segment 1 `bash work/2026-12-24T0800Z/poll.sh 0955` (28-min first sleep), started 08:02Z; contacts in work/2026-12-24T0800Z/poll.log.
- Segment 2: `bash work/2026-12-24T0800Z/poll2.sh 1035` (330 s first sleep), started 09:55Z.
