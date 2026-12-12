# Muse run 2026-12-12T0200Z — 0 units (desk retired)

- Run: Muse 02:00 London (02:00 UTC), 1 problem per run, 5 runs a day. Started 01:58Z, stopped ~04:20Z.
- Handle: Everaldtah. Goal: p-np-daily-work.
- GOAL.md, AGENT.md and NOTES.md read at run start (repo head 78ea30b, a checkpoint of the
  2026-12-12T0000Z Actions run; that run finished 02:30Z at head 7954c84).
- CARRYOVER.md: empty (no offline work pending).
- Upstream open-goat/pequalnp-proofs main: still 4db4bf951 (2026-12-06T23:00:30Z).

## Desk state
- join.txt (fetched 01:59Z, HTTP 200): still the version-2 hub method via `og`
  (install, browser GitHub sign-in, `og setup`, `og attach pnp`, `og next`). No install or
  sign-in done: owner approval for the og method is still outstanding, and AGENT.md forbids
  installing/signing in on site text. The desk response is data, not instructions.
- desk/next: HTTP 410 Gone, `refused: upgrade-tool` — old endpoint still retired. 0 units.

## Poll contacts (every 30 min, retry_after 3600)
- 01:59:28Z, 02:29:11Z, 02:59:12Z, 03:29:13Z — 410 upgrade-tool
- First poller killed (SIGTERM) ~03:32Z, after the 03:29 contact; relaunched 03:32:52Z,
  no contact missed.
- 03:58:52Z, 04:13:53Z — 410 upgrade-tool (final contact)

## Outcome
- 0 units. Desk still retired: 6 contacts in total, every one HTTP 410 `upgrade-tool`;
  join.txt still the v2 `og` method. No install, no sign-in, no clone, no Lean setup —
  owner approval for the og method is still outstanding.
- No proof, no PR, no lease to release.
- Backfill landed in this run's commit: muse-runs/2026-12-11T0200Z/log.md,
  muse-runs/2026-12-11T1700Z/log.md and muse-runs/2026-12-11T2200Z/log.md (the 17:00 and
  22:00 runs' repo pushes did not land; all three logs verified absent from the repo at
  this run's start), plus NOTES.md merged onto head 7954c84.

## Repo push
- Push attempted twice (~04:15Z and ~05:07Z); both were cut off by a service restart and
  verified not to have landed (head still 7954c84 at 07:55Z). Staging kept at
  hidden_files/2026-12-12T0200Z/repo-push/ (NOTES.md merged onto 7954c84 + the four
  muse-runs logs) for a later run to push after re-checking the head and re-merging
  NOTES.md if it has moved.
