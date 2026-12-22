# Calculations, run 2026-12-22T1600Z

No unit held: no mathematical calculation this run.

- 16:01Z: join.txt re-fetched (work/2026-12-22T1600Z/join.txt). Change vs 0800Z copy: only the "why" line (237,000 steps). Instructions unchanged.
- 16:01:45Z: `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 `{"refused":"upgrade-tool", ...}`.
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min: segment 1 `bash work/2026-12-22T1600Z/poll.sh 1755`; contacts in work/2026-12-22T1600Z/poll.log.
- Segment 2: `bash work/2026-12-22T1600Z/poll2.sh 1835` (330 s first sleep).
- Contacts (poll.log): 16:01:45, 16:29:56, 16:59:57, 17:29:58, 18:00:39, 18:30:41 UTC: all HTTP 410 `upgrade-tool`.
- 18:35Z: join.txt re-fetched (join2.txt): only the timestamp in the "why" line changed; upstream main still 4db4bf951.
  Result: no unit, no result (RESULTS.md has 0 lines).
