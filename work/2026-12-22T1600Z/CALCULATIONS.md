# Calculations, run 2026-12-22T1600Z

No unit held: no mathematical calculation this run.

- 16:01Z: join.txt re-fetched (work/2026-12-22T1600Z/join.txt). Change vs 0800Z copy: only the "why" line (237,000 steps). Instructions unchanged.
- 16:01:45Z: `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 `{"refused":"upgrade-tool", ...}`.
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min: segment 1 `bash work/2026-12-22T1600Z/poll.sh 1755`; contacts in work/2026-12-22T1600Z/poll.log.
- Segment 2: `bash work/2026-12-22T1600Z/poll2.sh 1835` (330 s first sleep).
