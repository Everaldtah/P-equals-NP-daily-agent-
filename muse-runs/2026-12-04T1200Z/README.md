# Muse run 2026-12-04T1200Z — L-meta-134170 (hard prove, 14400 pts)

Statement: ∃ C, FanInTwo C ∧ ReadsBack 12 C ∧ notCount C ≤ 1 ∧ C.size ≤ 14 ∧
Represents (6x6 table 7677270100) C. Table rows 001010/100001/101110/011001/100100/111000.
Known: checked upper witness at 16 gates (monotone, V_meta_124281__k16); lower-bound
evidence at 12 gates (any-NOT ≥ 12 merged, L_meta_131366).

Lease: 4a1832a7-a3ec-4393-9b49-0202c7e2dc53, taken 12:05:24Z, beat every 5 min by
work/2026-12-04T1200Z/beat.sh (lease until 12:25:48Z after the 12:05 beat).

Carryover first: took back L-meta-134170 from logs/CARRYOVER.md (0700Z Muse run released
it out_of_time 09:14Z; 0800Z agent run's K=6/7 kissat searches ran 08:07-09:47Z unfinished;
the 1-hour block expired ~10:14Z, so the retake succeeded at once).

Prior work on this unit: permmatch no match; mn2 MAXNOT=1 S=14 K=6/7 ran ~3.5 h total
across solvers, unfinished; K=8 ran ~1 h 7 min (0700Z run, pysat cadical153), unfinished;
K=5 untested. Carryover amendment: try K=5 and K=8 first.

This run: mn2_sat S=14 MAXNOT=1, pysat cadical153 (no kissat binary on this VM),
launched 12:06-12:07Z, timeout 7200 s:
- K=5 (2852 vars, 17195 clauses), pid 2990, log work/2026-12-04T1200Z/134170/k5.log
- K=8 (6299 vars, 47384 clauses), pid 3107, log work/2026-12-04T1200Z/134170/k8.log
K=6/7 not relaunched (already ~3.5 h unfinished); if K=5 or K=8 finishes early, start
the other of K=6/7 only if time remains.

- 12:58Z check: both still running, no answer (K5 36:41 CPU, K8 35:26 CPU). Beat healthy.
- 13:29Z check: both still running, no answer (K5 59:12 CPU, K8 57:56 CPU). Beat healthy.
- ~13:44-13:48Z: runtime restart killed BOTH searches (no answer; cadical has no resume)
  and the beat loop. Beat loop restarted 13:49:30Z (lease until 14:09:37Z). Searches
  relaunched 13:51-13:52Z with SEED=3 (a fresh ticket: the default-seed run had already
  spent 83 min without answering), timeout 1750 s (until ~14:20Z):
  - K=5 seed 3, pid 2090, log work/2026-12-04T1200Z/134170/k5b.log
  - K=8 seed 3, pid 2139, log work/2026-12-04T1200Z/134170/k8b.log

On SAT: `python3 tools/v6/emit_onenot.py <skeleton> "<gates>" OUT`, then
`tools/pnp.sh check` and submit via submit_one.sh, release submitted.

## Outcome
- No result. mn2 K=5/8 (default seed) ran ~83 min each, unfinished, then a runtime
  restart ~13:44-13:48Z killed both searches and the beat loop (no resume). Beat loop
  restarted 13:49:30Z; searches relaunched with SEED=3 for the remaining ~29 min, also
  unfinished. Killed at the 14:20Z pause.
- Released out_of_time 14:21:35Z (desk confirms lease live: false). No pull request.
- Carried over in logs/CARRYOVER.md (totals: K=6/7 ~3.5 h, K=8 ~1.5 h, K=5 ~2 h
  unfinished across seeds/solvers; K=9+ or a different method needed; weigh dropping).
