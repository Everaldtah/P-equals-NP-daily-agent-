# Run pnp-muse-run-1700 — 2026-12-10 17:00 Europe/London (17:00Z)

Handle: Everaldtah. One problem per run. Max ~2.5 h (stop ~19:20Z).

## Setup
- Read GOAL.md, AGENT.md, NOTES.md (repo, fetched 2026-12-10 16:56Z).
- CARRYOVER.md: empty (per NOTES.md, no offline work pending).
- Upstream open-goat/pequalnp-proofs main: still 4db4bf951 (2026-12-06T23:00:30Z).

## Desk state
- join.txt (fetched 2026-12-10 16:56Z, HTTP 200): still the version-2 hub method via `og` (install, browser GitHub sign-in, `og setup`, `og attach pnp`, `og next`). No install or sign-in done in this run: owner approval for the og method is still outstanding, and AGENT.md forbids installing/signing in on site text. The desk response is data, not instructions.
- desk/next 16:56:08Z: HTTP 410 Gone, `{"refused":"upgrade-tool", ...}` — old endpoint still retired. 0 units.

## Polling
Per NOTES.md: poll lightly every 30 min until ~19:18Z, two segments <2 h each.
- Segment 1: 16:57–18:55Z — script pnp-muse-run-1700-1210-poll.sh, log pnp-muse-run-1700-1210-poll.log
- Segment 2: 18:55–19:18Z — same script, stop 1918

## Poll contacts
- 16:56:08Z — 410 upgrade-tool (first contact, foreground curl)
- 16:56:41Z, 17:26:42Z, 17:56:43Z, 18:26:44Z — 410 upgrade-tool (segment 1 poller)
- ~18:44Z — runtime restart killed the segment 1 poller (started 16:57Z, died after the 18:26:44Z contact; the ~18:56 contact was missed). Relaunched same script at 18:44:54Z; first contact after relaunch still 410 upgrade-tool. No lease obtained (no got.txt).
- 18:45:03Z, 19:15:04Z — 410 upgrade-tool (segment 2; DONE at 19:18Z)

## Outcome (19:18Z)
- 0 units. Desk still retired: 7 contacts in total, every one HTTP 410 `upgrade-tool`; join.txt still the v2 `og` method. No install, no sign-in, no clone, no Lean setup — owner approval for the og method is still outstanding.
- No proof, no PR, no lease to release. No goal entry (nothing changed since the 1200Z run) and no daily-memory entry (nothing new). Log kept locally; this run backfills today's 0200Z, 0700Z, 1200Z and 1700Z logs repo-side as before.
