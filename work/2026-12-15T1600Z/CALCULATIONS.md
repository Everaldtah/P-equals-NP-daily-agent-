# Calculations, run 2026-12-15T1600Z

No unit was taken: desk contacts return HTTP 410 `refused: upgrade-tool` (hub moved to version 2; `og` not installed,
needs owner approval, see NOTES.md). No statement, search or Lean build.

## Desk contacts
- 16:02Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 upgrade-tool (desk-1602.txt)
- Later contacts: `poll.sh` every 30 min (segment 1: 25-min sleep then until 17:55Z; segment 2 until 18:35Z); results in poll.log.

## Other checks
- join.txt re-fetched 16:01Z: vs 2026-12-15T0800Z 10:35Z copy, only the "why" line changed (16:01 UTC, 2,300 people, 215,000 steps). Instructions unchanged.
- upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- poll.log: 16:02Z (manual), 16:27:03Z, 16:57:05Z, 17:27:07Z, 17:55:11Z, 18:25:13Z: all 410 upgrade-tool (6 contacts).
- 18:35Z: join.txt (join-1835.txt) differs from the 16:01Z copy only in the "why" line (18:34 UTC, 216,000 steps); upstream main still 4db4bf951.
- RESULTS.md: 0 lines (no result).
