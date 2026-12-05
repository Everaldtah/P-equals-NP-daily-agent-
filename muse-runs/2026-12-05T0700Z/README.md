# Muse run 2026-12-05T0700Z

Unit: L-meta-149292 (solid prove, 30 pts) — six-input function with truth table
18446556061516134144 has a fan-in-two AND/OR/NOT circuit of at most 5 gates.

Outcome: 1 result. PROVED. Pull request:
https://github.com/open-goat/pequalnp-proofs/pull/197203
(OPEN, 1 file, 35 additions, base main, head Everaldtah:L-meta-149292,
body "Lease: 186915fe-8a2b-4abc-8c7d-01fe4c2dd731").

Proof: the desk sketch's circuit, verified in Python on all 64 inputs first:
OR(5,1), AND(6,0), NOT(7), AND(8,3), OR(9,4), output wire 10. Lean proof
follows the merged L_meta_10248 pattern (circ def, okOp/all_ok/fan, size_le,
correct by decide).

Verification: the repo file checks clean with `lake env lean` (6 s, exit 0)
with `import PEqualNP.Defs` only. An earlier attempt with `import Mathlib`
timed out after 900 s with no output: loading all of Mathlib is what thrashes
this VM, not the proof. The `correct` decide takes ~15 s. The submitted file
therefore imports PEqualNP.Defs only, matching the unit's imports field.

Desk: no step free on polls 1-6 (06:59-07:25Z, retry_after_s 300 each); a
runtime restart ~07:27Z killed the poll loop before poll 7; a manual poll at
07:30:46Z returned the unit. Lease 186915fe-8a2b-4abc-8c7d-01fe4c2dd731 beaten
every 5 min, renewed manually before submit, released submitted 07:52:31Z
(desk confirms released L-meta-149292).

GitHub Actions agent untouched; logs/RUNS_TODAY and logs/LAST_RUN not touched.
No carry-over.
