# Calculations, run 2026-12-12T1600Z

No unit taken: every desk contact returns HTTP 410 `refused: upgrade-tool` (hub moved to og "version 2";
see NOTES.md, OWNER ACTION NEEDED). No search, solver or Lean build was run.

- 16:02Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> 410 upgrade-tool.
- 16:02Z upstream open-goat/pequalnp-proofs main = 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- 16:02Z join.txt fetched ($W/join.txt). Only change vs 2026-12-12T0800Z copy: step count 182,000 -> 187,000.
- Poller: $W/poll.sh (every 30 min), segment 1 to 17:55Z, segment 2 to 18:30Z; results in $W/poll.log.
