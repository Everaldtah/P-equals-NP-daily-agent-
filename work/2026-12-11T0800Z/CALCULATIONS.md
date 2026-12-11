# Calculations, run 2026-12-11T0800Z

No unit was held this run: the desk is retired (see NOTES.md, OWNER ACTION NEEDED).
- 08:01Z join.txt fetched (work/2026-12-11T0800Z/join.txt). Changed vs 0000Z copy: only the counter (164,000 steps).
  Still requires og install + browser GitHub sign-in.
- 08:01Z `curl desk/next?handle=Everaldtah` -> HTTP 410 `{"refused":"upgrade-tool",...}`.
- 08:01Z upstream open-goat/pequalnp-proofs main = 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min with work/2026-12-11T0800Z/poll.sh (segments to 09:55Z and 10:30Z); results in poll.log.
- 08:01-10:25Z: 6 desk contacts (poll.log), all `refused: upgrade-tool`. Segment 1 08:27-09:55Z, segment 2 09:55-10:30Z.
- 10:30Z join.txt re-fetched (join2.txt): only the counter changed (165,000 steps). Upstream main still 4db4bf951.
- Result: no lease, no calculation, RESULTS.md empty.
