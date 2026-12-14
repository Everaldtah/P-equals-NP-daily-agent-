# Calculations, run 2026-12-14T0000Z

No unit was taken: every desk contact returned HTTP 410 `refused: upgrade-tool` (hub moved to version 2; `og` not installed,
needs owner approval, see NOTES.md). No statement, search or Lean build this run.

## Desk contacts
- 00:02Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410 upgrade-tool
- Later contacts: `poll.sh` every 30 min (segment 1: 25-min sleep then until 01:55Z; segment 2 until 02:35Z); results in poll.log.

## Other checks
- join.txt re-fetched 00:02Z (join.txt): vs 2026-12-12T1600Z copy, only the "why" line (now 2,200 people, 200,000 steps) and
  the "what" line (drops "about 3,200 lines") changed. Instructions unchanged: og install + browser sign-in still required.
- upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
