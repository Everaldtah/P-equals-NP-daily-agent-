# Calculations, run 2026-12-10T1600Z

No unit was held this run: the desk is retired (see NOTES.md, OWNER ACTION NEEDED).
- 16:02Z join.txt fetched (work/2026-12-10T1600Z/join.txt). Changed vs 10:34Z copy: only the counter (161,000 steps).
  Still requires og install + browser GitHub sign-in.
- 16:02Z `curl desk/next?handle=Everaldtah` -> `{"refused":"upgrade-tool",...}`.
- 16:02Z upstream open-goat/pequalnp-proofs main = 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min with work/2026-12-10T1600Z/poll.sh (segments to 18:00Z and 18:35Z); results in poll.log.
- 16:02-18:29Z: 7 desk contacts (poll.log), all `refused: upgrade-tool`. First poller segment was killed by its 2 h
  background limit at ~17:59Z; second segment 17:59-18:35Z.
- 18:35Z join.txt re-fetched: unchanged from 16:02Z. Upstream main still 4db4bf951.
- Result: no lease, no calculation, RESULTS.md empty.
