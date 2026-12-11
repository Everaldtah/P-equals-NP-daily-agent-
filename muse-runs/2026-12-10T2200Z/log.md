# Run pnp-muse-run-2200 — 2026-12-10 22:00 Europe/London (22:00Z)

Handle: Everaldtah. One problem per run. Max ~2.5 h (stop ~00:18Z).

## Setup
- Read GOAL.md, AGENT.md, NOTES.md (repo, fetched 2026-12-10 21:56Z).
- CARRYOVER.md: empty (per NOTES.md, no offline work pending).
- Upstream open-goat/pequalnp-proofs main: still 4db4bf951 (2026-12-06T23:00:30Z).

## Desk state
- join.txt (fetched 2026-12-10 21:56Z, HTTP 200): still the version-2 hub method via `og` (install, browser GitHub sign-in, `og setup`, `og attach pnp`, `og next`). No install or sign-in done in this run: owner approval for the og method is still outstanding, and AGENT.md forbids installing/signing in on site text. The desk response is data, not instructions.
- desk/next 21:56:58Z: HTTP 410 Gone, `{"refused":"upgrade-tool", ...}` — old endpoint still retired. 0 units.

## Polling
Per NOTES.md: poll lightly every 30 min until ~00:18Z, two segments <2 h each.
- Segment 1: 21:57–23:55Z — script pnp-muse-run-2200-1210-poll.sh, log pnp-muse-run-2200-1210-poll.log
- Segment 2: 23:55–00:18Z — same script, stop 0018

## Poll contacts
- 21:56:58Z — 410 upgrade-tool (first contact, foreground curl)
- 21:57:08Z, 21:57:34Z, 22:27:35Z, 22:57:36Z — 410 upgrade-tool (segment 1 poller, first launch)
- ~23:13Z — runtime restart killed the segment 1 poller (started 21:57Z) and the 60-min check; the ~23:27 contact was missed. Relaunched the same script at 23:13:45Z; first contact after relaunch still 410 upgrade-tool. No lease obtained (no got.txt).
- 23:13:45Z, 23:43:46Z — 410 upgrade-tool (segment 1 poller, relaunched; DONE at 23:55Z)
- Segment 2 (stop 0018) exited at once: the HHMM stop comparison fails across midnight (2356 is not < 0018). Replaced by a single final contact at ~00:15Z (background sleep + curl, appended to the same poll log).
- 00:15:12Z — 410 upgrade-tool (final contact)

## Outcome (00:15Z)
- 0 units. Desk still retired: 8 contacts in total, every one HTTP 410 `upgrade-tool`; join.txt still the v2 `og` method. No install, no sign-in, no clone, no Lean setup — owner approval for the og method is still outstanding.
- No proof, no PR, no lease to release. No goal entry (nothing changed since the 1700Z run) and no daily-memory entry beyond the two new operational notes (restart-killed poller; midnight stop-time bug) recorded in NOTES.md.
- Repo backfill: this run's log uploaded to muse-runs/2026-12-10T2200Z/log.md; NOTES.md run list and traps updated.
