# Muse run 2026-12-01 22:00 London (pnp-muse-run-2200)

Handle: Everaldtah. One problem per run. Run window ~22:00-00:30 London; stop 10 min early (00:20Z).

## Desk

- 21:57:49Z plain `next` handed out L-meta-124117 at once (value, hard, 139 pts).
  Lease ca59c0c7-48a8-43e0-844e-91c225968471, expires 22:17:50Z at issue.
  Beat loop (run2200/beat.sh, every 240 s) renewing: lease live, expires_at
  22:30:36Z as of 22:11Z. Carryover: none (logs/CARRYOVER.md read 21:57Z).
- Title: "Six-by-six table 1465080801 on one active row and one active column
  needs exactly VALUE AND/OR gates of fan-in at most two, each reading
  earlier wires. No NOT."
- Statement: (∃ C, Monotone2 C ∧ ReadsBack 12 C ∧ C.size ≤ k ∧
  Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 1465080801 (6*i+j)) C)
  ∧ (∀ C, Monotone2 C → ReadsBack 12 C → Represents ... → k ≤ C.size).
  value_max 22 ("row" basis). File form: lean/PEqualNP/Outside/V_meta_124117__k<k>.lean.

## Table

Mask 1465080801, bit (6i+j), 18 ones:
```
row0: 1 0 0 0 0 1
row1: 1 1 1 1 0 1
row2: 1 0 1 0 1 1
row3: 0 0 1 0 1 0
row4: 1 1 1 0 1 0
row5: 1 0 0 0 0 0
```

## Computational work: exact least k

Own SAT encoder (run2200/rep6_search.py, Glucose3/CaDiCaL via pysat; 12 inputs,
36 one-hot promise points, output = last gate). Validated: a wrong 18-gate
hand construction was correctly returned UNSAT when fixed by assumptions; the
corrected 19-gate construction returns SAT and verifies on all 36 points.

- 19-gate circuit (row construction, verified): column ORs y0|y1, (y0|y1)|y2,
  F|y3, F|y5, F|y4, y2|y4, y0|y5, (y0|y5)|(y2|y4); row ANDs x_i & colset_i;
  OR of the 6 row terms. See hand19.txt / rep6_search.py HAND.
- 18-gate circuit (biclique cover, verified by simulation, 0 mismatches):
  K1={0,1,2}x{0,5}, K2={2,3,4}x{2,4}, K3={1,4}x{0,1,2}, K4={1}x{3},
  K5={5}x{0}; each K = (OR of rows) AND (OR of cols); OR of the 5 terms.
  Gates: (or 0 1)(or 12 2)(or 6 11)(and 13 14)(or 2 3)(or 16 4)(or 8 10)
  (and 17 18)(or 1 4)(or 6 7)(or 21 8)(and 20 22)(and 1 9)(and 5 6)
  (or 15 19)(or 25 23)(or 26 24)(or 27 28). So k ≤ 18.
- Exact searches: the VM has only ~1.5 shared CPUs, so running 4-5 solvers
  at once gave each only ~1/3 CPU and everything crawled. Consolidated
  22:41Z to two processes: S=17 (rep6_search3.py, CaDiCaL, pid 4786,
  s17b.log; strongest encoding: a<b ordering, every-gate-used, distinct
  gate vectors, no constant gates) and the depth-3 exact search below.
  Killed: S=17 search2/CaDiCaL (pid 4584), S=17 search3/Glucose (pid 5049),
  S=18 search3 diagnostic (pid 6685; it had not found the known 18-circuit
  in 5 min wall / 1:37 CPU, which the contention explains).
  NOTE: plain Glucose3 S=18 and CaDiCaL S=18 (a<b only) ran 10+ min with no
  answer and were killed; the encoding without the extra constraints is too
  weak for this 6x6. 6x6 exact SAT is known-hard (NOTES run 11: side-six
  monotone at 14-16 gates did not finish in 40 min).
- Biclique-cover-with-sharing heuristic (biclique_cover2.py, exact min-OR
  subproblem by BFS): enumerated 133 bicliques; edge-branching DFS (600 s
  cap) reached best 19 and timed out before exploring the region containing
  the known 18-cover, so it is INCONCLUSIVE (no cover < 19 found in the
  explored part). It can only bound depth-3 circuits anyway, not prove
  minimality. The 18-gate cover above stands as the best explicit circuit.

## Lean side: no certificate path for this statement shape

- No merged V_meta file in the fork contains "ReadsBack" (git grep over
  lean/PEqualNP/Outside/V_meta*): the merged value files are all 7-input
  HasCircuitSize values (CapLower/hcsLower machinery), a different template.
  There is no template or generator in the repo for a rep-style value proof
  (Monotone2 + ReadsBack 12 + Represents). The LRAT Promise pipeline
  (rep_lower_mask, NOTES run 9) is untested for this shape and would still
  need a value-file template built around it: a multi-run project, not
  finishable here.
- Lean build is blocked: the fork has no .lake/Mathlib cache; `lake exe cache
  get` (pid 4678, cache-get.log) ran 25 min (timeout 1500 s) and died without
  completing the mathlib4 fetch (egress proxy stall, same as the 17:00 run's
  3 failures). No Lean check was possible in this run; the 18-gate witness
  is verified by re-simulation only (upper124117.lean).
- Depth-3 exact search (biclique_cover3.py, pid 6873): DFS over biclique
  covers with best seeded at 18 and a lower-bound prune (exact shared-OR
  costs, memoized). Killed 22:49Z after ~6 CPU-min with no result: the
  per-node exact-OR-cost BFS made it too slow to complete in the run, and
  it was taking CPU from the SAT search. The depth-3 optimum (whether any
  depth-3 circuit beats 18) stays open; the unpruned enumeration
  (biclique_cover2.py) timed out at best 19, also inconclusive.
- `gh` is not logged in on this VM, so pnp.sh submit cannot run here; any PR
  would go through the GitHub connector tools instead.

## Outcome

- Lease EXPIRED (not released): beats succeeded 22:02-22:26Z, then every beat
  from 22:30:40Z on timed out (6 consecutive curl 28 timeouts, 0 bytes) — the
  desk became unreachable from this VM for ~25 min (same egress outage that
  killed the Mathlib fetch). Lease ca59c0c7-... expired 22:46:40Z; confirmed
  dead (live: false) 22:55:49Z. The old beat loop was killed 22:56Z.
- Retake attempt 22:56Z: plain `next` handed out a DIFFERENT unit,
  L-meta-124826 (value, hard, 143 pts, 6x6 table 7025194424, AND/OR/NOT with
  at most one NOT) — released at once as `other` (desk confirmed 22:57:34Z;
  this run's work is 124117 and it takes one problem per run).
- Retake of 124117 via `&gap=L-meta-124117` (pnp.sh `--unit` form):
  desk refused — "L-meta-124117 is not free to you now
  (resting_after_expiry). Ask without gap= for the next free unit."
  So 124117 cannot be re-leased to this handle this run; the S=17 search
  below is for the record only (a definitive k would still help a future
  run, since the value is what the next run needs).
- Exact k UNDETERMINED: k ≤ 18 (explicit 18-gate circuit, verified); the
  S=17 search (rep6_search3.py, CaDiCaL, pid 4786) ran ~52 CPU-min with no
  answer and was stopped at wrap-up (23:25Z). No PR. No Lean proof: no
  certificate generator exists for this rep-value statement shape, and
  `lake exe cache get` failed, so the witness could not even be Lean-checked.
- Saved to the agent repo under muse-runs/2026-12-01T2200Z/: the 18-gate
  Lean witness (UPPER ONLY, not Lean-checked) + this log.

## Notes for next run

- The desk is handing out units again (124117 came at once, no pause).
- Value units of this rep shape need a lower-bound certificate generator
  that does not exist yet: the value is computable by SAT, but the Lean
  proof of "no smaller circuit" is the blocker. Do not take rep value units
  expecting a same-run submission until that generator exists.
- If the S=17 searches come back UNSAT and S=18 SAT, k = 18 exactly.
