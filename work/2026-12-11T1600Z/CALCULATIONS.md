# Calculations, run 2026-12-11T1600Z

No unit taken: every desk contact returns HTTP 410 `refused: upgrade-tool` (hub moved to og "version 2";
see NOTES.md, OWNER ACTION NEEDED). No search, solver or Lean build was run.

- 16:03:38Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> 410 upgrade-tool.
- 16:03Z upstream open-goat/pequalnp-proofs main = 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- 16:03Z join.txt fetched ($W/join.txt): differs from 0800Z copy only in the step count (164,000 -> 169,000).
- Poller: $W/poll.sh (every 30 min), segment 1 from 16:29Z to 17:55Z, segment 2 to 18:35Z; results in $W/poll.log.
- Poll results (all `upgrade-tool`, 410): 16:03:46Z, 16:28:50Z, 16:58:51Z, 17:28:52Z, 17:55:08Z, 18:25:09Z. Poller ended 18:35Z. Results: 0.
