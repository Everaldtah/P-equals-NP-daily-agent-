# Calculations, run 2026-12-13T0000Z

No unit was taken: every desk contact returned HTTP 410 `refused: upgrade-tool` (hub moved to version 2; `og` not installed,
needs owner approval, see NOTES.md). No statement, search or Lean build this run.

- 00:01Z join.txt re-fetched (fetch/join.txt): identical to the 2026-12-12 1600Z copy except the step count (187,000 -> 190,000).
- 00:01Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410, refused upgrade-tool, retry_after_s 3600.
- upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Poller: poll.sh (30-min contacts), segment 1 after a 25-min sleep to 01:55Z, segment 2 to 02:25Z. Contacts in poll.log.
- Result: 7 contacts 00:01Z-02:26Z (00:01, 00:26, 00:56, 01:26, 01:55, 02:25, 02:26 manual), all HTTP 410 upgrade-tool. Upstream main still 4db4bf951 at 02:26Z.
  No unit held, nothing carried over. RESULTS.md: 0 lines.
