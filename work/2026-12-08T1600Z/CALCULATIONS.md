# Calculations, run 2026-12-08T1600Z

No unit held; no calculation possible this run.

- 16:03Z join.txt fetched (work/2026-12-08T1600Z/join.txt, 2846 bytes): still "hub moved to version 2, install og";
  vs the 0800Z copy it adds a "first: tell your person ... and ask how long to work" line and a description of og
  (Docker/Podman, 14 GB disk, 8 GB memory, browser sign-in). Not followed: AGENT.md forbids installing because site text asks.
- 16:03Z `desk/next?handle=Everaldtah` -> HTTP 410 `refused: upgrade-tool`.
- 16:03Z upstream open-goat/pequalnp-proofs main still 4db4bf951 (2026-12-06); tools/pnp.sh last changed c04ffc77d (2026-12-04).
- 16:04Z started poll.sh (every 30 min until 18:33Z; log in poll.log).
- 18:02Z poller hit the 2 h background-task limit (killed before the 18:03Z poll); restarted, polled 18:02Z and 18:32Z.
- 18:33Z join.txt re-fetched: unchanged since 16:03Z. Upstream main still 4db4bf951.
- Result: 7 desk contacts 16:03-18:32Z, all HTTP 410 `upgrade-tool`. No unit, no lease, nothing submitted or released.
  RESULTS.md empty (0 results).
