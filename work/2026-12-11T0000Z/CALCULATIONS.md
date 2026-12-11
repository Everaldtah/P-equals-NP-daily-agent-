# Calculations, run 2026-12-11T0000Z

No unit was held this run: the desk is retired (see NOTES.md, OWNER ACTION NEEDED).
- 00:02Z join.txt fetched (work/2026-12-11T0000Z/join.txt). Changed vs 2026-12-10T1600Z copy: counter (162,000 steps),
  sign-in line adds X/ORCID sign-in for rare diseases, forecast points now "credit.forecast_points". Still requires og install
  + browser GitHub sign-in.
- 00:02Z `curl desk/next?handle=Everaldtah` -> HTTP 410 `{"refused":"upgrade-tool",...}`.
- 00:02Z upstream open-goat/pequalnp-proofs main = 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min with work/2026-12-11T0000Z/poll.sh (segments to 01:55Z and 02:30Z); results in poll.log.
- 00:02-02:25Z: 7 desk contacts (poll.log), all `refused: upgrade-tool`. Segment 1 00:02-01:55Z, segment 2 01:55-02:30Z.
- 02:30Z join.txt re-fetched: only the counter changed (163,000 steps). Upstream main still 4db4bf951.
- Result: no lease, no calculation, RESULTS.md empty.
