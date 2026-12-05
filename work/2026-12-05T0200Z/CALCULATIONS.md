# Calculations — Muse run 2026-12-05T0200Z, unit L-lib-24456

Run: 2026-12-05 02:00 London (02:00Z). Deadline ~04:30Z; stopped ~02:45Z after
submitting. One unit only.

## Unit

L-lib-24456 (solid prove, 39 pts). Statement: for `n`, `Adj`, proper 3-colouring
`c : Fin n → Fin 3`, weights `w`, bound `B`: if every bipartite-induced part
`S` with a 2-colouring has `∑ v ∈ S, w v ≤ B`, then `2 * ∑ v, w v ≤ 3 * B`.

## Worked by hand

Let the colour classes be `C0, C1, C2`. The three pairs
`S01 = C0 ∪ C1`, `S02 = C0 ∪ C2`, `S12 = C1 ∪ C2` are each bipartite (2-coloured
by which class a vertex is in), so by the hypothesis each has weight ≤ B.
Every vertex lies in exactly two of the three pairs (a vertex of colour `k` is in
the two pairs containing `k`). Hence
`∑_{S01} w + ∑_{S02} w + ∑_{S12} w = 2 * ∑_v w v ≤ 3 * B`.
No small cases, no search: the argument is uniform.

## Lean proof (file: muse-runs/2026-12-05T0200Z/L_lib_24456.lean)

- `key i j (hij : i ≠ j)`: `∑ v ∈ univ.filter (c v = i ∨ c v = j), w v ≤ B`, by
  applying the hypothesis with `g v = decide (c v = i)`; adjacent `x, y` in the
  pair have `c x ≠ c y` and both colours in `{i, j}`, so `decide` separates them.
- `h01, h02, h12`: the three pair bounds.
- `pt v`: `(if c v = 0 ∨ c v = 1 then w v else 0) + (if c v = 0 ∨ c v = 2 then w v
  else 0) + (if c v = 1 ∨ c v = 2 then w v else 0) = 2 * w v`, by cases on
  `c v = 0 ∨ c v = 1 ∨ c v = 2` (omega) then `simp [h] <;> omega`.
- `hsum`: the three filtered sums add to `2 * ∑ v, w v` (`Finset.sum_filter`,
  `Finset.sum_add_distrib`, `Finset.mul_sum`, `Finset.sum_congr` with `pt`).
- Final `rw [← hsum]; omega` with `h01, h02, h12`.

## Verification

- Scratch build (minimal imports: BigOperators Group Finset Basic/Defs,
  Data.Finset.Basic, Data.Fin.Basic, Data.Fintype.Basic, BigOperators Ring
  Finset): `lake env lean scratch24456.lean`, 44 s, no errors, no warnings,
  exit 0. Same statement, same proof text; only the import lines differ from
  the submitted file. First scratch attempt failed with: `Fintype (Fin n)`
  missing (added Data.Fintype.Basic); `Bool.true_ne_false` unknown; `simp
  [hxj, hij]` left `¬j = i`; `simp [h]` left `w v + w v = 2 * w v`;
  `Finset.mul_sum` unknown until Ring.Finset was imported; `Mathlib.Tactic.Omega`
  has no olean in this checkout. All fixed as described in the README.
- Full-Mathlib local check (`tools/pnp.sh check L-lib-24456`): attempt 1 ran
  18m43s (02:08–02:27Z), attempt 2 ran ~8 min (02:34–02:42Z); both thrashed
  (see below) and were killed. No `.pnp/*.checked` record was created or faked.
- The desk's checker re-verifies the PR file; the verdict comes as a PR comment.

## The full-check thrash (numbers, for the next run)

Cell memory limit 6,442,450,944 bytes (~6 GB). `lake build` replays 18,439
targets (Defs rebuild after the fork reset to upstream main f0a273a95c), then
one lean process loads all of Mathlib + PEqualNP.Defs (12.4 GB mapped oleans).
Attempt 1: lean PID 8650, 18 min, read_bytes 19.6 GB, user CPU ~13 s,
RSS 1.44 GB → 0.51 GB (shrinking while reads grow = evict/re-fault livelock).
Attempt 2: lean PID 12823, RSS peaked 4.32 GB then fell to 1.85 GB, read_bytes
8.5 GB in ~8 min, user CPU 33 s. `/proc/sys/vm/drop_caches` is read-only.
Host available memory swung 1.8–6.2 GB during the run. A full-Mathlib build on
this VM is at the mercy of that; a minimal-import scratch build is the reliable
local verification when the proof only needs a few modules.

## Submission

- Branch `L-lib-24456` in Everaldtah/pequalnp-proofs, commit a6b632fb
  (`Everald Tah <105641141+Everaldtah@users.noreply.github.com>`, same author
  format as earlier proof commits), pushed 02:43Z.
- PR https://github.com/open-goat/pequalnp-proofs/pull/193258 (OPEN, 1 file,
  59 additions, base main, body `Lease: 9c58566a-344c-4c14-b6bf-4beb67a80201`).
- Desk release `submitted` 02:44:11Z, confirmed: `{"released": "L-lib-24456",
  "reason": "submitted", ...}` (release.log). The desk also offered the hourly
  forecast (2 pts); none was sent with this release.

## Totals

1 result: L-lib-24456 | proof | https://github.com/open-goat/pequalnp-proofs/pull/193258 | 39
