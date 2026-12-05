# Calculations — Muse run 2026-12-04T2200Z

Unit: L-lib-17165 (solid prove, 1672 pts). Find a circuit of at most 11 gates for
six-input table 18373840955213130499. Known best: 12 gates.
Lease: c7284659-aa18-4348-8edc-17e3c107b1f5, taken 2026-12-04T22:00:30Z, beaten every 4 min.
Deadline: stop work 00:20Z (2.5 h run from 22:00Z).

Note: carry-over L-meta-135852 was refused by the desk at 21:59Z
("not leased: L-meta-135852 is not free to you now (not open)") — dropped from
CARRYOVER.md. Took a fresh unit with plain `tools/pnp.sh next` instead.

## 22:04Z — gate-elimination bound
- `tools/ge/gedb.py 18373840955213130499` (venv python): b=9 via ('one',0,0):
  5-input restriction T=4008701969 b=8, 4-input leaf T=43973 b=7. Size >= 9 is
  certifiable; 10 and 11 are not ruled out.

## 22:05Z — known 12-gate circuit (sa6 validation)
- `sa6 18373840955213130499 12 60 1`: SAT in ~58 s (443,935,857 iters):
  `and 3 5;not 5;or 1 2;and 4 7;or 6 8;or 9 0;and 3 11;or 4 10;not 13;and 8 5;or 12 14;or 16 15`
  Verified 0/64 mismatches (run2200/verify.py). Tool and table encoding validated.

## Searches launched ~22:05Z (4 procs, 4 cores)
- sa6-11-s1 (pid 9984): `sa6 T 11 1500 1`
- sa6-11-s2 (pid 9985): `sa6 T 11 1500 2`
- synth10 (pid 9986): `synth.py 6 T 10 cadical153` (exact; no timeout, kill at pause)
- synth11 (pid 9987): `synth.py 6 T 11 cadical153` (exact; no timeout, kill at pause)

## 22:31Z — CPU-share note
- All four procs run at ~37% CPU (shared VM, 4 procs on 4 cores): TIME 9:40
  vs 25:39 elapsed. sa6's `secs` is CPU time (`clock()`), so 1500 CPU-s takes
  ~67 min wall; expect sa6 seeds to finish ~23:12Z. synth10/synth11 likewise
  ~2.7x slower in wall time than on a dedicated core. Logs are empty until
  a search finishes (buffered output).

## 22:54Z — runtime restart (same failure as 1700Z/1200Z runs)
- The 2400 s wait exec was killed (SIGTERM) ~22:54Z; the beat loop and all
  four searches died with it (no resume; sa6/synth output is buffered, so
  the killed runs left empty logs and ~50 min of search was lost).
- Lease was safe: last beat 22:54:01Z, expires 23:14:05Z, confirmed live via
  /desk/lease?id=. Beat loop restarted 22:55:23Z (pid 1745).
## 23:31Z — sa6 seeds 3, 4 finished (both NOTFOUND)
- sa6-11-s3: `NOTFOUND best=1 iters=5926000000` (800 CPU-s)
- sa6-11-s4: `NOTFOUND best=1 iters=5930000000` (800 CPU-s)
- Two independent seeds, ~5.9e9 iters each, closest circuits miss by 1 bit.
  Matches the run-26 pattern (k NOTFOUND best=1 after 700-900 CPU-s on 6
  tables; k likely optimal). synth10b/synth11b still running (13:16 CPU-min each).
- Wave 2 launched ~23:32Z in the freed slots:
  - sa6-11-s5 (pid 4237): `sa6 T 11 600 5` (~27 min wall)
  - cgp1 (pid 4238): `cgp.py 6 T 11 1500 1` (25 min wall; independent method)

## 23:59Z — wave 2 finished (both NOTFOUND)
- sa6-11-s5: `NOTFOUND best=1 iters=4478000000` (600 CPU-s)
- cgp1: `NOTFOUND best=(0, 12)` (1500 s) — a correct 12-gate circuit, none at 11.
- Totals on this unit: sa6 3 seeds, 2200 CPU-s, ~16.3e9 iters, all NOTFOUND
  best=1; CGP 1 seed NOTFOUND best=(0, 12); 12-gate circuit verified 0/64.
- synth10b/synth11b still running at 23:59Z (24:14 CPU-min each). synth10b is
  past the twin run's ~23 CPU-min UNSAT time; may finish before the pause.

## 00:08Z — pause and release
- synth10b (30:44 CPU-min) and synth11b (30:42 CPU-min) still unfinished;
  killed 00:08Z. Beat loop stopped after the release.
- Released L-lib-17165 as statement_seems_false at 00:08:41Z (desk confirms
  live: false). No pull request. Evidence: sa6 3 seeds NOTFOUND best=1
  (2200 CPU-s), CGP 1 seed NOTFOUND best=(0, 12), verified 12-gate circuit.
  Exact S=10 and S=11 searches did NOT finish — the release rests on the
  sa6/CGP evidence and the fleet pattern, not on a proof.
