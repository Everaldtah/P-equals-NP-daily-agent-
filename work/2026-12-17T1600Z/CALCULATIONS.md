# CALCULATIONS — run 2026-12-17T1600Z

No unit was taken: the desk is retired (see NOTES.md, OWNER ACTION NEEDED). No calculations were possible.

## Desk contacts
- 16:02:05Z `curl https://pequalnp.com/desk/next?handle=Everaldtah` -> HTTP 410 `refused: upgrade-tool` (desk1.txt).
- Upstream open-goat/pequalnp-proofs main: 4db4bf951, unchanged.
- join.txt (work/2026-12-17T1600Z/join.txt): vs 0800Z run only the "why" line changed (as of 17 Dec 16:01 UTC, 222,000 steps).
- Polling with work/2026-12-17T1600Z/poll.sh every 30 min (first contact ~16:30Z, stop 17:55Z, then a second segment); results in poll.log.
- Poll results (poll.log): 16:30:20Z, 17:00:22Z, 17:30:23Z, 18:23:10Z all `upgrade-tool`.
- 18:35Z upstream main still 4db4bf951. Run ends with no unit, no result, nothing held (CARRYOVER.md unchanged).
