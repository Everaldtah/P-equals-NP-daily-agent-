# Calculations, run 2026-12-13T1600Z

No unit was taken: every desk contact returned HTTP 410 `refused: upgrade-tool` (hub moved to version 2; `og` not installed,
needs owner approval, see NOTES.md). No statement, search or Lean build this run.

## Desk contacts
- 16:02:05Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 upgrade-tool, retry_after_s 3600 (saved: desk-1603.txt)
- Later contacts: `poll.sh` every 30 min (segment 1: 25-min sleep then until 17:55Z; segment 2 until 18:35Z); results in poll.log.

## Other checks
- join.txt re-fetched 16:02Z (fetch/join.txt): differs from 0800Z copy only in the step count (195,000 -> 198,000).
- upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
