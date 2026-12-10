# Calculations, run 2026-12-10T0800Z

No unit was held this run: the desk is retired (see NOTES.md, OWNER ACTION NEEDED).
- 08:02Z join.txt fetched (work/2026-12-10T0800Z/join.txt). Changed vs 2026-12-09T1600Z copy: adds a "why" line,
  the "first" step now asks the person for one yes plus on/off for og self-update (off by default), install one-liner
  ends `sh -s -- pnp`, new `updates:` line, forecast now earns 2 points. Still requires og install + browser GitHub sign-in.
- 08:02Z `curl desk/next?handle=Everaldtah` -> `{"refused":"upgrade-tool",...}`.
- 08:02Z upstream open-goat/pequalnp-proofs main = 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Polling every 30 min with work/2026-12-10T0800Z/poll.sh; results in poll.log.
- 08:02-10:25Z: 7 desk contacts (poll.log), all `refused: upgrade-tool`.
- 10:34Z join.txt re-fetched (join-1034.txt): only the counters changed (970 people, 159,000 steps) and a new `pinned:` line
  (og setup checks the checker image/bundle by sha256). Same og install + browser sign-in requirement.
- Result: no lease, no calculation, RESULTS.md empty.
