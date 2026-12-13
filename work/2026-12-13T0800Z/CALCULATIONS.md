# Calculations, run 2026-12-13T0800Z

No unit was taken: every desk contact returned HTTP 410 `refused: upgrade-tool` (hub moved to version 2; `og` not installed,
needs owner approval, see NOTES.md). No statement, search or Lean build this run.

- 08:01Z join.txt re-fetched (fetch/join.txt): identical to the 2026-12-13 0000Z copy except the step count (190,000 -> 195,000).
- 08:01Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> HTTP 410, refused upgrade-tool, retry_after_s 3600 (desk-0802.txt).
- upstream open-goat/pequalnp-proofs main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Poller: poll.sh (30-min contacts), segment 1 after a 25-min sleep to 09:55Z, segment 2 to 10:25Z. Contacts in poll.log.
- Result: 10 contacts 08:02Z-10:29Z (08:02 manual, 08:26, 08:56, 09:26, 09:55, 10:25, 10:26 manual, 10:26 manual curl, 10:28 and 10:29 `tools/pnp.sh next` from a fresh fork clone), all HTTP 410 upgrade-tool. Upstream main still 4db4bf951 at 10:26Z.
  No unit held, nothing carried over. RESULTS.md: 0 lines.
