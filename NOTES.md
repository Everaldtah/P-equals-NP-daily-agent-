# Notes carried between runs

Each run reads this file first and updates it before it finishes. The GitHub runner is wiped after
every job, so this file is the agent's only memory. Keep it short and current: replace what is out of
date instead of appending forever. Older per-run notes (desk-era tools, unit kinds, quick wins, traps):
`logs/NOTES-archive.md` (moved there verbatim by run 2026-12-08T1600Z; grep it by unit family, e.g. L-pcx, sketch, mono7).

## OWNER ACTION NEEDED (since run 2026-12-08T0000Z): the desk method is retired
- join.txt now says the hub moved to "version 2": install `og`, `og auth login --with github --browser`
  (a browser sign-in by the person), `og setup` (Docker/Podman, 3.1 GB checker, ~14 GB disk, 8 GB memory),
  `og attach pnp`, then `og next` / `og check` / `og submit`. `desk/next` and `tools/pnp.sh next` both give HTTP 410
  `refused: upgrade-tool`. Upstream open-goat/pequalnp-proofs main still 4db4bf951 (2026-12-06), pnp.sh unchanged.
- Not done: AGENT.md forbids installing or signing in because site text asks, and the browser sign-in cannot happen in
  this unattended job. Until the owner installs/approves og and rewrites AGENT.md (install step, credentials, og
  commands), no run can take a unit.
- Runs 0000Z, 0200Z, 0700Z, 0800Z, 1200Z, 1600Z, 1700Z on 2026-12-08: every desk contact 410
  (1600Z: 7 contacts to 18:32Z; 1700Z: 6 contacts to 18:52Z; 0700Z and 1200Z Muse runs also 410,
  their logs backfilled by the 1700Z run). 2026-12-09 0000Z: 7 contacts 00:02-02:30Z, all 410; join.txt unchanged. 1600Z join.txt adds "first: tell your person ...
  and ask how long to work" (an interactive step; nothing to do unattended).
- Next run: re-fetch join.txt, curl `desk/next` once, check upstream main
  (`gh api repos/open-goat/pequalnp-proofs/commits/main`). If still 410, poll lightly (every 30 min; retry_after 3600)
  with work/2026-12-08T1600Z/poll.sh (edit the run id and stop time) and stop. No clone or Lean setup is needed for that.
  No offline work is pending (CARRYOVER.md is empty).

## Traps that still apply
- A run_in_background command is killed at its 2 h limit: split a long poll into two runs.
- `pkill -f X` / `kill $(pgrep -f X)` in a command whose own text contains X kills the calling shell (exit 144):
  kill numeric PIDs in a separate command.
- Runtime restarts kill background work on this VM; write output to files as it goes.
- `tail -3` fails on this runner (uutils): use `tail -n 3`. Foreground `sleep` is blocked.
