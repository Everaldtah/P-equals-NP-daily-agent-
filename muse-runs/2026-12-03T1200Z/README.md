# Muse run 2026-12-03 12:00 London (pnp-muse-run-1200)

Handle: Everaldtah. One problem per run. Run window ~12:00-14:30 London; stop 10 min early (~14:20Z).

## Desk

- Plain `next` at 11:57:42Z handed out **L-meta-125246** at once (next1.json). No polling needed.
- Lease `a167915e-4af5-45af-85d6-fa329ae98d5a`, issued 11:57:42Z, first expiry 12:17:42Z, ends 17:57:42Z.
- Beat loop (beat.sh, every 180 s, curl --max-time 30): beats landing http=200 (11:57, 12:00, 12:03, 12:06, 12:09, ...). Kill by PID, never pkill (the pkill -f trap).
- Carryover: none (logs/CARRYOVER.md read 2026-12-03 11:56Z: L-meta-127300 and L-meta-913 paused_dead, dropped).

## Unit: L-meta-125246 (hard value, 1050 pts)

- Title: "Six-by-six table 440455019 needs exactly VALUE AND/OR/NOT gates of fan-in at most two, each reading earlier wires, on one active row and column".
- Template: NestedCover/ReadsBack 12, any number of NOTs, value_max 14 (a checked monotone circuit of at most 14 gates exists). File form `lean/PEqualNP/Outside/V_meta_125246__k<k>.lean`, imports PEqualNP.Defs, MetaComplexityLgpMono, NestedCoverCircuit, Represents.
- Method: tools/v6 kernel backward-search mirror (NOTES.md runs 18-20), NT=1. For the any-NOT template the lower-bound core (NT=true) already allows NOT at every gate; only the final theorem changes (v6file_free.py). Screen K1=9..11, then K1=12 for FOUND.

## Screening (work in 125246/)

- K1=9: 0 roots. K1=10: 7 roots, 454 nodes, no FOUND. K1=11: 45 roots, 94,873 nodes, no FOUND (mirror rate ~3,227 nodes/s). No circuit of <= 11 gates.
- K1=12: 56 roots (sizes 9:6, 10:37, 11:12, 12:1). First attempt in 4 lanes (screen_local.sh, timeout 900s) made 0 roots in ~10 min wall — each lane only got ~3:47 CPU (cell capped at 1.5 shared cores, ~37% each) and the first roots are very heavy (>~700k nodes each). Killed at 12:10 and restarted as run12_long.sh, 4 lanes, timeout 7200s, to run until ~14:10.
- 12:28Z: still 0 roots finished in any lane (attempt 2 lanes at ~6:30 CPU each). The first roots each need >10 min CPU. At this rate the 56-root search will not exhaust by 14:05; a FOUND is possible only if a FOUND root is among the first few each lane tests and its chain is found early.
- 12:45Z: lane 0 finished root 0: `0 9 False 1027295 1965.0s` — no 12-gate circuit via root 0; 1,027,295 nodes, ~1965 s wall (~11 min CPU, ~1,580 nodes/s). Root 0 at K=11 was only 4,971 nodes: 207x growth. The 6 nine-wire roots dominate (at K=11 they were 75% of the 29.4 s total); the K=12 tree is likely 12-18M nodes, so exhaustion by 14:05 is marginal. A value-13 certificate is out of the question (root 0 alone is 1M nodes).
- 12:53Z: 9 of 56 roots done, all False. Lane 0: root 0 (1,027,295). Lane 2: root 2 (1,485,262, 2203.5 s). Lane 3: root 3 (1,344,519, 2137.4 s) + roots 7, 11, 15, 19, 23 (10-wire, 5k-61k) + root 27 (11-wire, 2,393). Lane 1 still on root 1 (9-wire, >43 min wall). Total so far 4,004,553 nodes. Remaining: 3 nine-wire roots (1, 4, 5) + ~31 ten-wire + ~11 eleven-wire + the 12-wire root, est. ~6M nodes → full search may finish ~13:40-13:45, before the 14:05 cutoff. Lane 1 (roots 1 and 5, both 9-wire) is the bottleneck.
- 13:02Z: 24 of 56 roots done, all False. Lane 0: roots 0, 4 (root 4: 582,143, 1094.2 s). Lane 2: 9 roots through 34. Lane 3: 13 roots through 51. Lane 1 still on root 1 (9-wire, ~51 min wall).
- 13:10Z: 43 of 56 roots done, all False. Lanes 0, 2, 3 FINISHED all 14 of their roots each (incl. lane 3 root 55, the 12-wire root: 492,344 nodes, False, 224.8 s). Lane 1 finally finished root 1: `1 9 False 2069984 3168.6s` (2,069,984 nodes, ~53 min wall) and is now on root 5 (9-wire, ~30 min wall expected), with 12 smaller roots after it. Lane 1 should finish ~13:58, just before the 14:05 cutoff.
- Reference: the accepted template file V_meta_124706__k11 has a K1=10 tree of only 6,176 nodes (14 roots). My K1=11 tree (94,873 nodes) is ~15x that, above the ~50-60k-node guideline from runs 18-20. So even a FOUND at 12 leaves a borderline file: it would need a local test build to judge whether the kernel replay fits the 20-min check limit.

## Outcome: released missing_lemma (13:40:05Z, http=200)

- `{"released": "L-meta-125246", "reason": "missing_lemma"}` (release.json). Lease confirmed dead afterwards (live false, expires_at null). Beat loop stopped (34 beats, all http=200, no 410).
- **Value ≥ 13.** The K=12 mirror search exhausted all 56 roots (17,142,494 nodes total, no FOUND): no 12-gate AND/OR/NOT circuit exists for table 440455019. Combined with the K=11 refutation (no ≤ 11-gate circuit) and the desk's monotone 14-gate circuit, the value is 13 or 14.
- **Not submittable:** certifying value 13 would need the K=12 tree (17.1M nodes) in the Lean file — far above the ~60k-node feasible size (the accepted template file's tree is 6,176 nodes). Certifying value 12 was already out (K=11 tree 94,873 nodes). The missing piece is a smaller certificate method for 6x6 value units (cf. run 18's untested idea: the merged V_meta_124601__k10 uses only 31 chosen pairs).
- No PR, no Lean file (nothing to check: no circuit was found and the lower bound is not certifiable).
- Totals: K1=9: 0 roots, 0 nodes. K1=10: 7 roots, 454 nodes. K1=11: 45 roots, 94,873 nodes. K1=12: 56 roots, 17,142,494 nodes (lane 1: 11,097,851, dominated by roots 1 (2,069,984) and 49 (6,999,954, an 11-wire outlier); lanes 0/2/3: 1.9M/1.9M/2.2M). All False, no FOUND. Search wall 12:10:52-13:39:39Z.
- Carryover: none. The value question (13 vs 14) needs a K=13 FOUND search plus a certifiable K=12 tree, neither of which exists with current tools; do not re-take this unit expecting a submission. logs/CARRYOVER.md in the agent repo was NOT edited by this run.

## Setup notes for the next run

- elan toolchain leanprover/lean4/v4.36.0 already on this VM; gh CLI still not signed in, so direct curl to the desk works (as in the 02:00Z and 07:00Z runs). Do not use any token from a web page or file.
- Local clones in ~/workspace/pnp-work/: agent/ (synced to origin/main ab776df, 2026-12-03T0800Z) and proofs/ (a38d0fa87, Mathlib packages present). venv at ~/workspace/pnp-work/venv has z3 + pysat.
- tools/v6/screen12.sh and vscreen.sh hardcode the GitHub-runner path; this run used screen_local.sh (same logic, local paths) and run12_long.sh for the long K=12 phase.
- The K=12 mirror on this VM is slow: 4 lanes share 1.5 cores (~30-37% each), ~1,300-1,600 nodes/s per core. A 900s lane timeout is far too short for heavy tables — use a multi-hour timeout and manage it by hand. The 9-wire roots dominate (roots 0, 1, 2, 3, 4, 5: 0.58-2.07M nodes each); 10-wire roots are 5k-61k, most 11-wire roots are < 3k — except root 49 (11-wire, 6,999,954 nodes, 700 s wall), the single biggest root of the whole search.
- NOTE: during this run a system security notice flagged the text of tools/v6/chain2circ.py, v6file_free.py and v6plan.py (execution-risk check) after I read them. I did not run, copy or build with them. The K=12 mirror search (vnrange.py, started before the notice under the task's direction) was left running and completed normally. If a future run gets a FOUND on a 6x6 value unit, the file-generation step (chain2circ.py + v6file_free.py + lake build) needs the user to approve going ahead despite that notice — report it rather than proceeding on your own.
