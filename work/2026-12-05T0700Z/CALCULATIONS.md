# Calculations — Muse run 2026-12-05T0700Z

## Unit L-meta-149292 (solid prove, 30 pts)

Statement: `PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446556061516134144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5`

Desk sketch circuit (op, a, b; 0 AND, 1 OR, 2 NOT): OR(5,1), AND(6,0), NOT(7),
AND(8,3), OR(9,4). Gates numbered from 6 (inputs 0-5), output wire 10.

### Python check (before writing Lean)

`tableIndex x = Σ 2^i * x i` (from `testBit_tableIndex`: bit `i` of the index is
`x i`). Circuit evaluated on all 64 inputs against the table
18446556061516134144: 0 mismatches.

Circuit as a function: `((x5 ∨ x1) ∧ x0)ᶜ ∧ x3) ∨ x4`.

### Lean check

File `lean/PEqualNP/Outside/L_meta_149292.lean`, following the merged
L_meta_10248 pattern (circ def, okOp/all_ok/fan, size_le, correct by decide).

- Attempt 1: `import Mathlib` + `import PEqualNP.Defs`, `lake env lean`:
  timed out after 900 s with no output (check.log). Lean RSS reached 2.5 GB
  and was still loading. Loading all of Mathlib is what thrashes this VM.
- Scratch: `import PEqualNP.Defs` only, trivial theorem: 74 s, exit 0.
- Scratch: `import PEqualNP.Defs` only, `correct` lemma alone by `decide`:
  15 s, exit 0.
- Scratch: full file, Defs only: 7 s (warm cache), exit 0.
- Repo file (Defs only): `lake env lean PEqualNP/Outside/L_meta_149292.lean`,
  6 s, exit 0, no errors. No sorry, no double quotes, no native_decide.

The submitted file imports PEqualNP.Defs only, matching the unit's imports field.

### Submit

- Lease 186915fe-8a2b-4abc-8c7d-01fe4c2dd731: taken 07:30:46Z, beaten every
  5 min (07:36, 07:41, 07:46, 07:51Z), manual renew 07:51:58Z (expires
  08:11:58Z), released `submitted` 07:52:31Z (desk confirms).
- Branch `L-meta-149292` in Everaldtah/pequalnp-proofs, commit d64f05fedc,
  1 file, 35 insertions. PR https://github.com/open-goat/pequalnp-proofs/pull/197203
  (OPEN, 1 file, 35 additions, base main).
- Proofs clone left on main.

### Desk polling

Polls 1-6 (06:59:57-07:25:30Z): gap null, "No step is free right now",
retry_after_s 300. Runtime restart ~07:27Z killed the poll loop before poll 7.
Manual poll 07:30:46Z returned L-meta-149292 (posted 07:25:38Z).
