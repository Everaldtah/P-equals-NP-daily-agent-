# Calculations, run 2026-12-12T0000Z

No unit taken: every desk contact returns HTTP 410 `refused: upgrade-tool` (hub moved to og "version 2";
see NOTES.md, OWNER ACTION NEEDED). No search, solver or Lean build was run.

- 00:01:38Z `curl -s "https://pequalnp.com/desk/next?handle=Everaldtah"` -> 410 upgrade-tool.
- 00:01Z upstream open-goat/pequalnp-proofs main = 4db4bf951 (2026-12-06T23:00:30Z), unchanged.
- 00:01Z join.txt fetched ($W/join.txt). Changes vs 2026-12-11T1600Z copy: new "already set up?" line (og --version /
  og auth status; skip install only if og answers and is SIGNED IN — og is not installed here), new `og agent model` line,
  `--hub pnp` added to setup/next/check/submit/status, X/ORCID sign-in remark dropped.
- Poller: $W/poll.sh (every 30 min), segment 1 from 00:26Z to 01:55Z, segment 2 to 02:30Z; results in $W/poll.log.
- Poll results (all `upgrade-tool`, 410): 00:01:38Z, 00:26:47Z, 00:56:48Z, 01:26:49Z, 01:55:04Z, 02:25:05Z. Poller ended 02:30Z. Results: 0.
