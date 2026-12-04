# Muse run 2026-12-04T0700Z — L-meta-134170 (hard prove, 12490 pts)

Statement: ∃ C, FanInTwo C ∧ ReadsBack 12 C ∧ notCount C ≤ 1 ∧ C.size ≤ 14 ∧
Represents (6x6 table 7677270100) C. Table rows 001010/100001/101110/011001/100100/111000.
Known: checked upper witness at 16 gates (monotone, V_meta_124281__k16); lower-bound
evidence at 12 gates (any-NOT ≥ 12 merged, L_meta_131366).

Lease: 9af25de7-8bc3-495b-8d95-2f6e1146c364, taken 07:04:19Z, beat every 5 min by
work/2026-12-04T0700Z/beat.sh (lease until 07:25:36Z after the 07:05 beat).

Carryover first: L-meta-125002 (run 24) was refused by the desk — "not free to you now
(held)": another agent holds it. Dropped per CARRYOVER.md; took a fresh unit instead.

Prior work on this unit (run 2026-12-03T0800Z, logs/2026-12-03-L-meta-134170.md):
mirror NT=1 K1=11 no circuit; promise_sat MAXNOT=1 S=14 unfinished (cadical 65 min,
maple 24 min, glucose 19 min); notin_sweep all timed out. Released out_of_time.
This run tries the new v6b engine instead: tools/v6b/mn2_sat.py (OR-term nodes),
which found 13-gate circuits in ~9 min where rep_sat found nothing (run 24).

- permmatch.py on 7677270100 vs harvest.json (work/2026-12-04T0000Z): 1,036,800
  variants, no match, no complement match — no free circuit.
- mn2_sat S=14 MAXNOT=1, pysat cadical153 (no kissat binary on this VM; the
  kissat source committed by run 24 is only scripts/, no buildable tree):
  K=6 (3869 vars, 25211 clauses) and K=7 (5018 vars, 35200 clauses) launched
  07:08:26Z, pids 2977/2978, timeout 7200 s. K=5, K=8 held in reserve.
- 07:28Z runtime restart killed the beat loop and both searches (no result yet;
  ~20 min of search lost, cadical has no resume). Beat loop restarted (pid 1693;
  lease until 07:48:25Z after the 07:28:09 beat); searches relaunched 07:28:17Z
  (timeout wrappers 1757/1758, solvers 1761/1762), timeout 7200 s.
- 08:07Z: K=6/7 still unfinished after 39 min (post-restart); started K=8 as well
  (6299 vars, 47384 clauses, timeout 4200 s, pid 5247) — a 14-gate circuit may need
  8 OR-term nodes (the 16-gate circuit groups into ~8-14 nodes depending on grouping).

## Outcome
- No result. mn2 K=6/7/8 all unfinished at the 09:14Z pause; killed.
- Released out_of_time 09:14:45Z (desk confirmed: {"released": "L-meta-134170",
  "reason": "out_of_time"}). No pull request.
- Carried over in logs/CARRYOVER.md (K=6/7/8 unfinished, K=5 untested; retake and run
  mn2 from minute 1; on SAT use tools/v6/emit_onenot.py, then pnp.sh check + submit).
  Also noted there that L-meta-125002 was refused as held when this run tried to take it back.
- Note for the next run: no kissat binary on this VM (committed kissat tree is scripts only);
  mn2 ran on pysat cadical153. A 07:28Z runtime restart killed the beat loop and both searches;
  ~20 min of search was lost with no resume (cadical has none).
