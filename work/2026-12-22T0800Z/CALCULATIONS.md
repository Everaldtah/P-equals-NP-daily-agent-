# Calculations, run 2026-12-22T0800Z

No unit held: no mathematical calculation this run.

- 08:02Z: join.txt re-fetched (work/2026-12-22T0800Z/join.txt). Change vs 0000Z copy: only the "why" line (234,000 steps). Instructions unchanged.
- 08:02:29Z: `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 `{"refused":"upgrade-tool", ...}`.
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min: segment 1 `bash work/2026-12-22T0800Z/poll.sh 0955`; contacts in work/2026-12-22T0800Z/poll.log.
- Segment 2: `bash work/2026-12-22T0800Z/poll2.sh 1035` (330 s first sleep).
- Contacts (poll.log): 08:02:29, 08:31:36, 09:01:37, 09:31:38, 10:00:42, 10:30:43 UTC: all HTTP 410 `upgrade-tool`.
- 10:35Z: join.txt re-fetched (join2.txt): only the "why" line changed (235,000 steps); upstream main still 4db4bf951.
  Result: no unit, no result (RESULTS.md has 0 lines).
