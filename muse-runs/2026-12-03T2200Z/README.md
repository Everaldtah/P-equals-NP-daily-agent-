# Muse run 2026-12-03 22:00 London (pnp-muse-run-2200)

Handle: Everaldtah. One problem per run. Run window ~22:00-00:30 London; stop 10 min early (~00:20Z).

## Desk

- Carryover from logs/CARRYOVER.md (run 2026-12-03T1600Z): L-meta-125445 and L-meta-125394.
- Took L-meta-125445 back first (curl `next?handle=Everaldtah&value=1&gap=L-meta-125445`, 22:01:11Z).
  Lease `bcc433e3-6fa7-4231-ac78-b3f4becbeee5`, issued 22:01:11Z (fresh, NOT stale),
  first expiry 22:21:11Z, ends 04:01:11Z. Beat loop (beat.sh, every 180 s): 200s so far.
  Holding 1 of 9. Points in lease terms: 14400.
- NOTE: the 17:00 run's hand-taken value leases all died with 410s (stale issued_at, 55-88 min
  before the take). This lease's issued_at is fresh, and beats are landing 200 — watching it.

## Unit: L-meta-125445 (hard value, any-NOT 6x6)

- Title: "Six-by-six table 15462172515 needs exactly VALUE AND/OR/NOT gates of fan-in at most two,
  each reading earlier wires, on one active row and column".
- Template: any-NOT (no notCount limit), value_max 16. File V_meta_125445__k<k>.lean.
- Done already (run 23 + 17:00 run): lower bound 13 certifiable — plans12.json 49 roots, 0 fails
  (work/2026-12-03T1600Z/125445/plans12.json); v6 mirror K1=12 exhausted (359,865 nodes, no FOUND)
  so no 12-gate circuit exists; value >= 13.
- Missing: a 13-gate AND/OR/NOT circuit. Prior 13-gate searches all unfinished when killed at pauses:
  promise_sat kissat S=13 plain + OUTOP=1 (~61 min), rep_sat SEED=1 (~51 min), rep_sat OUTOP=0 SEED=2,
  topo_sat 114 shapes plain NOTFOUND, FREE=3 unfinished, HS=12 FREE=1 NOTFOUND, HS=12 FREE=2 unfinished.

## Setup

- Local clones in ~/workspace/pnp-work/: agent/ reset to origin/main 425f475 (17:00 Muse run commit),
  proofs/ reset to origin/main e968711a6f. elan leanprover/lean4:v4.36.0.
- venv ~/workspace/pnp-work/venv has z3 + pysat. /tmp was wiped by the runtime restart, so kissat
  rebuilt 22:00Z (/tmp/kissat/build/kissat); cadical rebuilding (tools/build_cadical.sh).
- lake build PEqualNP.Defs completed 22:0xZ (5163 jobs, success).
- Work dir: ~/workspace/pnp-work/run2200-1203/125445/ (search logs there).

## Searches (started ~22:02-22:06Z, all kissat, timeout 7000 s)

- rep_sat S=13 SEED=3 (rs13_seed3.log)
- rep_sat S=13 SEED=4 OUTOP=0 (rs13_seed4_op0.log)
- promise_sat rep 6 6 T 13 MONO=0 SYM=1 OUTOP=0 (ps13_op0.log) — fresh output-op split (plain + OUTOP=1 tried in run 23)
- topo_sat FREE=4 (topo_f4.log) — local copy topo_sat_local.py with the fork path fixed
  (the script hardcodes the GitHub-runner path; with it, 0 shapes were harvested)

## 22:23Z check-in

- All lanes still running, no answer. Beats: 8x http=200, no 410. Cadical built 22:12Z.
- Added 22:23Z: rep_sat S=13 SEED=5 via pysat cadical153 (rs13_seed5_cad.log) — new solver on the compact encoding.

## 22:49Z check-in

- All 5 lanes still running, no answer. Beats: 16x http=200, no 410. Kissat lanes ~15 min CPU each.
- Added 22:52Z: promise_sat OUTOP=0 via the cadical binary (ps13_op0_cad.log) — a copy of
  promise_sat.py with the solver swapped to /tmp/cad/src/build/cadical (promise_sat_cad.py);
  the decode logic is unchanged, so a SAT prints the gates and verifies them. New solver on
  the 457k-clause encoding. Six lanes now share ~1.5 cores.

## 23:16Z check-in

- All 6 lanes still running, no answer. Beats: 25x http=200, no 410.
- Kissat lanes ~31-32 min CPU each; cadical binary 17:37 CPU. topo FREE=4 still working through 114 shapes.

## 23:57Z check-in

- All 6 lanes still running, no answer. Beats: 39x http=200, no 410.
- Kissat lanes ~31-32 min CPU each (rep_seed3 30:57, rep_seed4 31:40, promise_op0 32:30); cadical binary 17:37 CPU.
- The three kissat lanes' 7000 s timeouts expire ~23:59Z; topo FREE=4 ~00:03Z; cadical153 ~00:13Z; cadical binary ~00:22Z.

## Outcome: released out_of_time (00:11:16Z)

- **Runtime restart ~00:10Z killed all searches and the beat loop** (and wiped /tmp again:
  kissat and cadical binaries gone). All six lane logs end with only their header lines —
  no SAT, no UNSAT, no topo hit. 43 beats, all http=200, no 410: this lease stayed live
  the whole run (unlike the 17:00 run's stale leases, which died with 410s).
- Released L-meta-125445 as out_of_time (release.json confirms). No PR, no Lean file.
- **Value >= 13 stands** (K1=12 mirror exhausted, plans12 0 fails). The 13-gate circuit question
  for table 15462172515 is still open. Total 13-gate SAT time this run: rep_sat kissat seeds 3, 4
  (~1h55m wall each, ~31 min CPU), promise_sat kissat OUTOP=0 (~1h55m wall, ~32 min CPU),
  rep_sat cadical153 seed 5 (~1h45m wall), promise_sat cadical binary OUTOP=0 (~1h20m wall),
  topo_sat FREE=4 over 114 harvested 13-gate shapes (unfinished).
- Carryover: L-meta-125445 stays in logs/CARRYOVER.md (updated with this run's attempts);
  L-meta-125394 still listed there too. Next run: re-take 125445, resume 13-gate SATs
  (fresh seeds; cadical binary on the promise encoding is a new, still-live lane worth
  continuing — it had only ~1h20m). Note topo_sat.py hardcodes the GitHub-runner fork path;
  on this VM use the local copy (topo_sat_local.py) with the path fixed.
- 0 results this run.
