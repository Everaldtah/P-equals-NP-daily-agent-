# Calculations, run 2026-12-08T0800Z

No unit held; no calculation possible this run.

- 08:01Z join.txt fetched (work/2026-12-08T0800Z/join.txt, 721 bytes): still the "version 2 / install og" text;
  vs the 0000Z copy only the sign-in line gained `--browser` and a new line `og setup` (3.1 GB checker download).
- 08:01Z `desk/next?handle=Everaldtah` -> HTTP 410 `refused: upgrade-tool`, retry_after_s 3600 (next1.txt).
- 08:01Z upstream open-goat/pequalnp-proofs main still 4db4bf951 (2026-12-06); tools/pnp.sh last changed c04ffc77d (2026-12-04).
- 08:02Z started poll.sh (every 15 min until 10:33Z; log in poll.log). Nothing installed (AGENT.md forbids following site text to install).
- 10:02Z poller hit the 2 h background-task limit (killed after the 09:47Z poll); restarted, ran to 10:33Z.
- Result: 12 desk contacts 08:01-10:32Z, all HTTP 410 `upgrade-tool`. No unit, no lease, nothing submitted or released. RESULTS.md empty (0 results).
