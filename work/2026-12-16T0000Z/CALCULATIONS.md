# Calculations, run 2026-12-16T0000Z

No unit was taken: desk contacts return HTTP 410 `refused: upgrade-tool` (hub moved to version 2; `og` not installed,
needs owner approval, see NOTES.md). No statement, search or Lean build.

## Desk contacts
- 00:02Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> `{"refused":"upgrade-tool",...}` (HTTP 410)
- Then `work/2026-12-16T0000Z/poll.sh 0158` after a 25-min sleep (one contact every 30 min); results in `poll.log`.

## Other checks
- join.txt fetched 00:02Z (`join.txt`): vs 2026-12-15T1600Z copy, step count now 217,000 and the "what" line adds the og zip size (231 KB); instructions unchanged.
- Upstream `open-goat/pequalnp-proofs` main: 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- Poll results (`poll.log`): 00:02:39Z, 00:27:42Z, 00:57:43Z, 01:27:45Z, 01:57:46Z, 02:25:01Z: all `upgrade-tool` (HTTP 410). 6 contacts, no lease.
- Second segment: `command sleep 1610; work/2026-12-16T0000Z/poll.sh 0226` (one contact).

- 02:29:59Z (after the workflow re-prompt): cloned fork to ../pequalnp-proofs, `bash tools/pnp.sh next` -> curl 410, `refused: upgrade-tool`. 
- 02:30:12Z (second re-prompt): `bash tools/pnp.sh next` -> 410 `upgrade-tool`. 8 contacts total.

## Result
No unit, no result; RESULTS.md not created. Stopped at the 02:35Z pause; nothing held, CARRYOVER.md unchanged.
