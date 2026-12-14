# Calculations, run 2026-12-14T0800Z

No unit was taken: desk contacts return HTTP 410 `refused: upgrade-tool` (hub moved to version 2; `og` not installed,
needs owner approval, see NOTES.md). No statement, search or Lean build.

## Desk contacts
- 08:01Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 upgrade-tool (desk-0802.txt)
- Later contacts: `poll.sh` every 30 min (segment 1: 25-min sleep then until 09:55Z; segment 2 until 10:35Z); results in poll.log.

## Other checks
- join.txt re-fetched 08:01Z: vs 2026-12-14T0000Z copy, only the "why" line changed (08:00 UTC, 205,000 steps). Instructions unchanged.
- upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- poll.log: 08:01:26Z (manual), 08:26:31Z, 08:56:33Z, 09:26:34Z, 09:55:09Z, 10:25:10Z: all 410 upgrade-tool (6 contacts).
- 10:35Z: join.txt (join-1035.txt) differs from the 08:01Z copy only in the timestamp; upstream main still 4db4bf951.
- RESULTS.md: 0 lines (no result).
