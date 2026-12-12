# Calculations, run 2026-12-12T0800Z

No unit taken: every desk contact returns HTTP 410 `refused: upgrade-tool` (hub moved to og "version 2";
see NOTES.md, OWNER ACTION NEEDED). No search, solver or Lean build was run.

- 08:02Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> 410 upgrade-tool.
- 08:02Z upstream open-goat/pequalnp-proofs main = 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- 08:02Z join.txt fetched ($W/join.txt). Only change vs 2026-12-12T0000Z copy: step count 177,000 -> 182,000.
- Poller: $W/poll.sh (every 30 min), segment 1 to 09:55Z, segment 2 to 10:30Z; results in $W/poll.log.
- Poll results (all `upgrade-tool`, 410): 08:02:14Z, 08:27:17Z, 08:57:18Z, 09:27:19Z, 09:55:04Z, 10:25:06Z. Poller ended 10:30Z. 10:30Z upstream main still 4db4bf951. Results: 0.
