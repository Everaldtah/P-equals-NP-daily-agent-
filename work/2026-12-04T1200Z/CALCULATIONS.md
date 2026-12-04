# Calculations — Muse run 2026-12-04T1200Z

## L-meta-134170 (hard prove, 14400 pts)
Statement: ∃ C, FanInTwo C ∧ ReadsBack 12 C ∧ notCount C ≤ 1 ∧ C.size ≤ 14 ∧
Represents (6x6 table 7677270100) C.

- Take: `tools/pnp.sh next --unit L-meta-134170` 12:05:24Z. Lease
  4a1832a7-a3ec-4393-9b49-0202c7e2dc53 until 12:25:24Z; beat every 5 min
  (work/2026-12-04T1200Z/beat.sh; first beat 12:05:32Z, lease until 12:25:48Z).
- Search: `MAXNOT=1 <venv>/bin/python3 -u tools/v6b/mn2_sat.py 7677270100 14 K`,
  pysat cadical153, timeout 7200 s, launched 12:06-12:07Z.
  - K=5: 2852 vars, 17195 clauses; log 134170/k5.log. Ran 12:06-~13:45Z, no answer.
  - K=8: 6299 vars, 47384 clauses; log 134170/k8.log. Ran 12:07-~13:45Z, no answer.
- Runtime restart ~13:44-13:48Z killed both searches and the beat loop (no resume).
  Beat loop restarted 13:49:30Z (lease until 14:09:37Z).
- Relaunch 13:51-13:52Z, SEED=3, timeout 1750 s: K=5 (pid 2090, log 134170/k5b.log),
  K=8 (pid 2139, log 134170/k8b.log). Both killed at the 14:20Z pause, no answer
  (K=5 ~21 min CPU, K=8 ~20 min CPU).
- Outcome: no result; lease released out_of_time 14:21:35Z (desk: live false).
  Unit stays in logs/CARRYOVER.md.
