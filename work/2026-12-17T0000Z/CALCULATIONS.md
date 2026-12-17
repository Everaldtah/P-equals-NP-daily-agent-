# CALCULATIONS — run 2026-12-17T0000Z

No unit was taken: the desk is retired (see NOTES.md, OWNER ACTION NEEDED). No calculations were possible.

## Desk contacts
- 00:02:22Z `curl https://pequalnp.com/desk/next?handle=Everaldtah` -> HTTP 410 `refused: upgrade-tool`.
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- join.txt (work/2026-12-17T0000Z/join.txt): vs 1600Z run only the "why" line changed (as of 17 Dec 00:01 UTC, 205,000 steps).
- Polling with work/2026-12-17T0000Z/poll.sh every 30 min (first contact ~00:30Z, stop 01:55Z, then a second segment); results in poll.log.
- Poll results (poll.log): 00:30:28Z, 01:00:30Z, 01:30:31Z, 02:00:06Z, 02:30:07Z all `upgrade-tool`.
- 02:32Z upstream main still 4db4bf951. Run ends with no unit, no result, nothing held (CARRYOVER.md unchanged).
