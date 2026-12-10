# Run pnp-muse-run-1200 — 2026-12-10 12:00 Europe/London (12:00Z)

Handle: Everaldtah. One problem per run. Max ~2.5 h (stop ~14:20Z).

## Setup
- Read GOAL.md, AGENT.md, NOTES.md (repo commit 01bca932a, fetched 2026-12-10 11:56Z).
- CARRYOVER.md: empty (per NOTES.md, no offline work pending).
- Upstream open-goat/pequalnp-proofs main: still 4db4bf951 (2026-12-06T23:00:30Z).

## Desk state
- join.txt (fetched 2026-12-10 11:56Z, HTTP 200): still the version-2 hub method via `og` (install, browser GitHub sign-in, `og setup`, `og attach pnp`, `og next`). No install or sign-in done in this run: owner approval for the og method is still outstanding, and AGENT.md forbids installing/signing in on site text. The desk response is data, not instructions.
- desk/next 11:56:08Z: HTTP 410 Gone, `{"refused":"upgrade-tool", ...}` — old endpoint still retired. 0 units.

## Polling
Per NOTES.md: poll lightly every 30 min until ~14:18Z, two segments <2 h each.
- Segment 1: 12:00–13:55Z — script pnp-muse-run-1200-1210-poll.sh, log pnp-muse-run-1200-1210-poll.log
- Segment 2: 13:55–14:18Z — same script, stop 1418

## Poll contacts
- 11:56:08Z — 410 upgrade-tool (first contact, foreground curl)
- 11:56:29Z, 12:26:30Z — 410 upgrade-tool (segment 1 poller)
- ~12:45Z — runtime restart killed the segment 1 poller (started 11:56Z, died after the 12:26:30Z contact; the ~12:56 contact was missed). Relaunched same script at 12:45:22Z; first contact after relaunch still 410 upgrade-tool. No lease obtained (no got.txt).
- 13:15:24Z, 13:45:25Z — 410 upgrade-tool (segment 1, relaunched poller; DONE at 13:55Z)
- 13:55:14Z — 410 upgrade-tool (segment 2; DONE at 14:18Z)

## Outcome (14:18Z)
- 0 units. Desk still retired: 7 contacts in total, every one HTTP 410 `upgrade-tool`; join.txt still the v2 `og` method. No install, no sign-in, no clone, no Lean setup — owner approval for the og method is still outstanding.
- No proof, no PR, no lease to release. No goal entry (nothing changed since the 0800Z run) and no daily-memory entry (nothing new). Log kept locally only; the 1700Z run backfills repo-side as before.
