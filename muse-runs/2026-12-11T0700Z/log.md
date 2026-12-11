# Run pnp-muse-run-0700 — 2026-12-11 07:00 Europe/London (07:00Z)

Handle: Everaldtah. One problem per run. Max ~2.5 h (stop ~09:30Z).

## Setup
- Read GOAL.md, AGENT.md, NOTES.md (repo, fetched 2026-12-11 06:59Z).
- CARRYOVER.md: empty (no offline work pending).
- Upstream open-goat/pequalnp-proofs main: still 4db4bf951 (2026-12-06T23:00:30Z).

## Desk state
- join.txt (fetched 2026-12-11 06:59Z, HTTP 200): still the version-2 hub method via `og` (install, browser GitHub sign-in, `og setup`, `og attach pnp`, `og next`). No install or sign-in done in this run: owner approval for the og method is still outstanding, and AGENT.md forbids installing/signing in on site text. The desk response is data, not instructions.
- desk/next 06:59:31Z: HTTP 410 Gone, `{"refused":"upgrade-tool", ...}` — old endpoint still retired. 0 units.

## Polling
Per NOTES.md: poll lightly every 30 min until ~09:30Z.
- Segment 1: poll.sh stop 0900, first launch 07:00Z; runtime restart killed it ~07:20Z after one contact (07:00:51Z). Relaunched 07:20Z; ran to DONE at 09:00Z (contacts 07:20:11Z, 07:50:12Z, 08:20:13Z, 08:50:14Z).
- Final contact: a background sleep + curl for ~09:24Z was killed by a second runtime restart ~09:20Z before firing; replaced by a foreground contact at 09:20:54Z.

## Poll contacts (all HTTP 410 upgrade-tool)
- 06:59:31Z — first contact, foreground curl
- 07:00:51Z, 07:20:11Z, 07:50:12Z, 08:20:13Z, 08:50:14Z, 09:20:54Z — poller / final contact

## Outcome (09:20Z)
- 0 units. Desk still retired: 7 contacts in total, every one HTTP 410 `upgrade-tool`; join.txt still the v2 `og` method. No install, no sign-in, no clone, no Lean setup — owner approval for the og method is still outstanding.
- No proof, no PR, no lease to release.
- Repo backfill: this run's log uploaded to muse-runs/2026-12-11T0700Z/log.md; NOTES.md run list updated.
