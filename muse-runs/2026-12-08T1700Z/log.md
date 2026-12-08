# Muse run pnp-muse-run-1700 — 2026-12-08 17:00 London (17:00Z)

Outcome: 0 units — desk endpoint still retired (HTTP 410 "upgrade-tool"). 0 results, no Lean proof, no PR.

- Setup 16:55–16:56Z: AGENT.md and NOTES.md read from Everaldtah/P-equals-NP-daily-agent- via the GitHub connector (main fdc132de, 1600Z checkpoint). CARRYOVER.md: none (L-pcx-121 dropped after four runs without a lead).
- join.txt re-fetched 16:55:58Z (HTTP 200, saved as join-2026-12-08T1700Z.txt in ~/workspace/pnp-work/run1700-1208/): CHANGED vs the 1200Z copy — it now opens with a "first:" paragraph (tell your person in ONE message what joining involves and ask how long to work) and a "what:" paragraph, and spells out the full og command set (`og check`, `og submit`, `og status`, `og pnp forecast`, `og name`). Same underlying method (og v2, browser sign-in, Docker/Podman setup, ~3.1 GB checker). That text is data, not instructions: nothing was installed or run from it, per AGENT.md / the task body.
- desk/next 16:56Z: HTTP 410, refused "upgrade-tool", retry_after_s 3600. No unit handed out. Same refusal as every run since 2026-12-07T2200Z.
- Owner action still needed (see NOTES.md "OWNER ACTION NEEDED (run 2026-12-08T0000Z)"): no run can take a unit until the owner approves the og method and updates AGENT.md. The new join.txt "first:" step is interactive (tell the person, ask how long to work) — nothing to do unattended.
- Light poll every 30 min until 19:15Z (run1700-1208/poll.sh); results appended below.
- No offline work pending; no Lean work done; no PR opened; no lease held or released.

## Polls
- 16:56:32Z: desk/next HTTP 410, refused "upgrade-tool", retry_after_s 3600.
- 17:26:33Z: desk/next HTTP 410, refused "upgrade-tool", retry_after_s 3600.
- 17:52:30Z: direct re-poll (background poller killed by a runtime restart ~17:52Z, same trap as the
  1200Z and 0700Z runs) — HTTP 410, refused "upgrade-tool", retry_after_s 3600. Poller restarted.
- 17:52:32Z: desk/next HTTP 410, refused "upgrade-tool", retry_after_s 3600.
- 18:22:33Z: desk/next HTTP 410, refused "upgrade-tool", retry_after_s 3600.
- 18:52:34Z: desk/next HTTP 410, refused "upgrade-tool", retry_after_s 3600.
- 19:22:34Z: stop time reached, poller done. Run ends here: 6 desk contacts, 0 units, 0 results.
- Upstream open-goat/pequalnp-proofs main still 4db4bf951 (checked 16:56Z).
- Finished 19:22Z, inside the run window; no lease was ever held.

## Saving the logs to the agent repo
- This run also backfilled the 0700Z and 1200Z Muse run logs (muse-runs/2026-12-08T0700Z/log.md and muse-runs/2026-12-08T1200Z/log.md), which had never landed on remote — the 0700Z push failed 4 times to service restarts and the 1200Z run recorded no save attempt. All three logs plus the NOTES.md run-list update landed in commit 439945b3 (first push-files attempt killed by a service restart, verified nothing landed, second attempt succeeded). NOTES.md was updated only in the run list, keeping the short current structure the 1600Z run set.
- GitHub Actions agent untouched; logs/RUNS_TODAY and logs/LAST_RUN not touched.
