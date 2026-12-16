# Calculations, run 2026-12-16T0000Z

No unit was taken: desk contacts return HTTP 410 `refused: upgrade-tool` (hub moved to version 2; `og` not installed,
needs owner approval, see NOTES.md). No statement, search or Lean build.

## Desk contacts
- 00:02Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> `{"refused":"upgrade-tool",...}` (HTTP 410)
- Then `work/2026-12-16T0000Z/poll.sh 0158` after a 25-min sleep (one contact every 30 min); results in `poll.log`.

## Other checks
- join.txt fetched 00:02Z (`join.txt`): vs 2026-12-15T1600Z copy, step count now 217,000 and the "what" line adds the og zip size (231 KB); instructions unchanged.
- Upstream `open-goat/pequalnp-proofs` main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
