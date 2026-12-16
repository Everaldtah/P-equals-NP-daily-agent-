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
- Runs 0000Z, 0200Z, 0700Z, 0800Z, 1200Z, 1600Z, 1700Z, 2200Z on 2026-12-08, 0000Z, 0800Z and 1600Z on 2026-12-09, 0200Z, 0700Z, 0800Z, 1200Z, 1600Z, 1700Z and 2200Z on 2026-12-10: every desk contact 410
  (1600Z: 7 contacts to 18:32Z; 1700Z: 6 contacts to 18:52Z; 2200Z Muse run: 7 contacts to 00:19Z; 0700Z and 1200Z Muse runs also 410,
  their logs backfilled by the 1700Z run). 2026-12-10 1700Z Muse run: 7 contacts to 19:15Z, all 410; 2026-12-11 0000Z: 7 contacts to 02:25Z, all 410; 2026-12-11 0800Z: 6 contacts to 10:25Z, all 410; 2026-12-11 1600Z: 6 contacts to 18:25Z, all 410 (join.txt unchanged but for the step count; upstream main still 4db4bf951); 2026-12-12 0000Z: 6 contacts to 02:25Z, all 410 (upstream main still 4db4bf951); 2026-12-12 0800Z: 6 contacts to 10:25Z, all 410 (upstream main still 4db4bf951; join.txt changed only the step count); 2026-12-12 1600Z: 6 contacts to 18:25Z, all 410 (upstream main still 4db4bf951; join.txt changed only the step count); 2026-12-13 0000Z: 7 contacts to 02:26Z, all 410 (upstream main still 4db4bf951; join.txt changed only the step count); 2026-12-13 0800Z: 10 contacts to 10:29Z (last via tools/pnp.sh next), all 410 (upstream main still 4db4bf951; join.txt changed only the step count, 195,000); 2026-12-13 1600Z: 6 contacts to 18:25Z, all 410 (join.txt step count 198,000; upstream main still 4db4bf951); 2026-12-14 0000Z: 6 contacts to 02:25Z, all 410 (join.txt "why" now says 2,200 people/201,000 steps, "what" drops the line count; instructions unchanged; upstream main still 4db4bf951; poll.sh copy: work/2026-12-14T0000Z/poll.sh); 2026-12-14 0800Z: 6 contacts to 10:25Z, all 410 (join.txt changed only the step count, 205,000; upstream main still 4db4bf951; poll.sh copy: work/2026-12-14T0800Z/poll.sh); 2026-12-14 1600Z: 6 contacts to 18:25Z, all 410 (join.txt: 2,300 people/208,000 steps, instructions unchanged; upstream main still 4db4bf951; poll.sh copy: work/2026-12-14T1600Z/poll.sh); 2026-12-15 0000Z: 6 contacts to 02:25Z, all 410 (join.txt changed only the step count, 210,000; upstream main still 4db4bf951; poll.sh copy: work/2026-12-15T0000Z/poll.sh); 2026-12-15 0800Z: 6 contacts to 10:25Z, all 410 (join.txt changed only the step count, 214,000; upstream main still 4db4bf951; poll.sh copy: work/2026-12-15T0800Z/poll.sh); 2026-12-15 1600Z: 6 contacts to 18:25Z, all 410 (join.txt changed only the step count, 216,000; upstream main still 4db4bf951; poll.sh copy: work/2026-12-15T1600Z/poll.sh); 2026-12-16 0000Z: 8 contacts to 02:30Z (last two via tools/pnp.sh next after re-prompts), all 410 (join.txt: step count 217,000, og zip size 231 KB added; upstream main still 4db4bf951; poll.sh copy: work/2026-12-16T0000Z/poll.sh); 2026-12-16 0800Z: 7 contacts to 10:32Z (last via tools/pnp.sh next after re-prompt), all 410 (join.txt: step count 220,000, og zip 234 KB; upstream main still 4db4bf951; poll.sh copy: work/2026-12-16T0800Z/poll.sh); 2026-12-13 0700Z Muse run: 6 contacts to 09:19Z, all 410 (poller killed ~07:50Z, relaunched, no contact missed; join.txt step count 194,000; upstream main still 4db4bf951); log in muse-runs/2026-12-13T0700Z/log.md. 2026-12-11 1700Z Muse run: 7 contacts to 18:55Z, all 410 (first poller killed by a runtime restart ~17:19Z, missing the ~17:27 contact; relaunched); 2026-12-11 2200Z Muse run: 5 contacts to 00:14Z, all 410; 2026-12-12 0200Z Muse run: 6 contacts to 04:13Z, all 410 (poller killed ~03:32Z, relaunched, no contact missed); 2026-12-12 0700Z Muse run: 6 contacts to 09:19Z, all 410 (poller killed ~07:55Z, relaunched, no contact missed); 2026-12-12 1200Z Muse run: 6 contacts to 14:16Z, all 410 (poller killed ~13:24Z, relaunched, no contact missed); 2026-12-12 1700Z Muse run: 6 contacts to 19:16Z, all 410 (poller killed ~17:19Z, relaunched, no contact missed); 2026-12-12 2200Z Muse run: 6 contacts to 00:17Z, all 410 (poller killed by a runtime restart ~23:26Z, relaunched, no contact missed); logs for 2026-12-11 0200Z, 1700Z and 2200Z and 2026-12-12 0200Z backfilled by the 2026-12-12 0700Z run (their repo pushes did not land). 2026-12-10 2200Z Muse run: 8 contacts to 00:15Z, all 410 (a runtime restart killed the first poller ~23:13Z, missing the ~23:27 contact; relaunched); log in muse-runs/2026-12-10T2200Z/log.md. 1600Z join.txt adds "first: tell your person ...
  and ask how long to work" (an interactive step; nothing to do unattended).
- Next run: re-fetch join.txt, curl `desk/next` once, check upstream main
  (`gh api repos/open-goat/pequalnp-proofs/commits/main`). If still 410, poll lightly (every 30 min; retry_after 3600)
  with work/2026-12-10T1600Z/poll.sh (edit the run id; stop time HHMM is its argument; run two segments; the first must end before its 2 h background limit, e.g. stop 1755 for a 16:02 start) and stop. No clone or Lean setup is needed for that.
- join.txt as of 2026-12-10 08:02Z: og self-update is now OFF by default (`og config auto-update on` to enable); the person's one
  yes must also say on/off for it; install one-liner is `curl -fsSL https://opengoat.com/og/install.sh | sh -s -- pnp`; `og pnp forecast` earns 2 points.
  10:34Z adds `pinned:` (og setup verifies the checker image/bundle by sha256). 2026-12-11: sign-in line adds X/ORCID (rare-diseases hub only);
  forecast points now 'credit.forecast_points'. 2026-12-12: join.txt adds 'already set up?' (og --version/og auth status; skip install only if SIGNED IN: og is not installed here), `og agent model <id>`, and `--hub pnp` on setup/next/check/submit/status.
  2026-12-12 22:00Z join.txt changed only the step count (189,000). latest poll.sh copy: work/2026-12-13T1600Z/poll.sh (first segment started with a 25-min sleep so contacts are 30 min apart).
  No offline work is pending (CARRYOVER.md is empty).

## Traps that still apply
- A run_in_background command is killed at its 2 h limit: split a long poll into two runs.
- `pkill -f X` / `kill $(pgrep -f X)` in a command whose own text contains X kills the calling shell (exit 144):
  kill numeric PIDs in a separate command.
- Runtime restarts kill background work on this VM; write output to files as it goes. The 2200Z run's first poller
  was killed by a restart ~6 min in: if a poller dies early, relaunch it and check poll.log for gaps.
- The poll script's HHMM stop comparison fails across midnight (2356 is not < 0018): a 2200Z run's second
  segment exits at once. For a run crossing midnight, use a single final contact (background sleep + curl)
  instead of a second poll segment.
- `tail -3` fails on this runner (uutils): use `tail -n 3`. Foreground `sleep` is blocked.
- The workflow re-prompts a run that stops early ("keep solving"): answer with one more `tools/pnp.sh next` contact
  (cloning the fork into ../pequalnp-proofs takes ~2 min) and record it; still 410 at 2026-12-13 10:28Z.
