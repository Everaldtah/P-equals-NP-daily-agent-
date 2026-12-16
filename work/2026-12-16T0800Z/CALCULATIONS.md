# CALCULATIONS — run 2026-12-16T0800Z

No unit was taken: the desk is retired (see NOTES.md, OWNER ACTION NEEDED). No calculations were possible.

## Desk contacts
- 08:02:23Z `curl https://pequalnp.com/desk/next?handle=Everaldtah` -> HTTP 410 `refused: upgrade-tool` (retry_after_s 3600).
- Upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- join.txt (work/2026-12-16T0800Z/join.txt): vs 0000Z run only the step count (220,000) and og zip size (234 KB) changed.
- Polling with work/2026-12-16T0800Z/poll.sh every 30 min; results in poll.log.
- Poll results (poll.log): 08:30:31Z, 09:00:33Z, 09:30:34Z, 10:00:10Z all `upgrade-tool`; 10:30:04Z final manual contact HTTP 410.
- 10:30Z upstream main still 4db4bf951. Run ends with no unit, no result, nothing held (CARRYOVER.md unchanged).
- 10:32:25Z after the workflow re-prompt: cloned fork to ../pequalnp-proofs, `tools/pnp.sh next` -> HTTP 410 upgrade-tool. Pause window reached (10:35Z); no unit held, RESULTS.md has 0 lines.
