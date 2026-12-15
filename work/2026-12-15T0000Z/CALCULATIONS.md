# Calculations, run 2026-12-15T0000Z

No unit was taken: desk contacts return HTTP 410 `refused: upgrade-tool` (hub moved to version 2; `og` not installed,
needs owner approval, see NOTES.md). No statement, search or Lean build.

## Desk contacts
- 00:02Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 upgrade-tool (desk-0002.txt)
- Later contacts: `poll.sh` every 30 min (segment 1: 25-min sleep then until 01:55Z; segment 2 until 02:35Z); results in poll.log.

## Other checks
- join.txt re-fetched 00:02Z: vs 2026-12-14T1600Z copy, only the "why" line changed (15 Dec 00:01 UTC, 2,300 people, 209,000 steps). Instructions unchanged.
- upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- poll.log: 00:02:18Z (manual), 00:27:25Z, 00:57:27Z, 01:27:28Z, 01:55:13Z, 02:25:15Z: all 410 upgrade-tool (6 contacts).
- 02:35Z: join.txt (join-0235.txt) differs from the 00:02Z copy only in the "why" line (02:34 UTC, 210,000 steps); upstream main still 4db4bf951.
- RESULTS.md: 0 lines (no result).
