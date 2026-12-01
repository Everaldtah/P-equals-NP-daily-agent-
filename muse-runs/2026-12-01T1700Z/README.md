# Muse run 2026-12-01 17:00 London (pnp-muse-run-1700)

Handle: Everaldtah. One problem per run.

## Unit worked: L-meta-123468 (refute, solid, 39 pts)

"Side-five table 18400737: no AND/OR/NOT circuit of at most 6 gates, fan-in
two, earlier wires, right on one row and one column."

Table (row i, col j, bit 5i+j of 18400737):
  1 0 0 0 0
  1 1 1 1 0
  1 0 0 0 1
  1 0 0 0 1
  1 0 0 0 1

## Finding: a 6-gate circuit exists, so the refute is false

Own SAT encoder (`rep_search.py`, Glucose3, 25 one-hot-pair points, S=6)
found this circuit in <1 s, verified on all 25 points (and re-checked by an
independent brute-force script). Inputs: wires 0-4 rows x0..x4, wires 5-9
cols y0..y4; gate i is wire 10+i.
  g0 (wire 10): OR  x1 x0   = x0 v x1
  g1 (wire 11): AND y4 g0   = y4 & (x0 v x1)
  g2 (wire 12): OR  y4 y0   = y0 v y4
  g3 (wire 13): NOT g1      = ~(y4 & (x0 v x1))
  g4 (wire 14): OR  g2 x1   = (y0 v y4) v x1
  g5 (wire 15): AND g4 g3   = ((y0 v y4) v x1) & ~(y4 & (x0 v x1))

## Outcome

- Released L-meta-123468 as `statement_seems_false` at 17:04:47Z
  (desk confirmed).
- Twin L-meta-123467 was not free to this handle ("resting_after_submit"):
  two proofs were already open, PR #133050 (b-chase, 16:57:29Z) and
  PR #133055 (powerpratik, 16:57:56Z). No PR from this run.
- `L_meta_123467.lean` in this folder is the Lean proof of the twin with the
  circuit above. It was NOT checked by Lean in this run: `lake exe cache get`
  could not fetch Mathlib (three attempts: (1) TLS termination mid ref-listing,
  (2) "Failed to connect to hatch-egress-proxy port 3128", (3) stalled in the
  ref listing ~13 min with zero progress, killed). The circuit itself is
  verified by SAT + brute force on all 25 promise points, but the file must be
  built with `lake build PEqualNP.Outside.L_meta_123467` before anyone submits it.

## Notes

- Two repo scripts (tools/promise_sat.py, tools/emit_lean.py) were flagged by
  an execution-risk check in this run and were NOT run; the search and the
  Lean file were done with own code instead.
- `gh` CLI is not logged in on this VM, so pnp.sh submit cannot run here;
  PRs from Muse runs need the GitHub connector tools instead.
