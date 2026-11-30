# Carry-over

Units a run paused on, for the next run to continue (AGENT.md, Continuing in the next run).

## L-meta-20290 (hard prove, 223 pts), released out_of_time ~02:25Z by run 2026-11-30T0000Z
Statement: PEqualNP.Represents.RepSizeAtMost (fun u v : Fin 8 => (525294032877098160 : ℕ).testBit (8 * u.val + v.val)) 24
(AND/OR fan-in 2 on the one-a-side promise; inputs x0..x7 = wires 0..7, y0..y7 = wires 8..15).
Table rows: r0 {4,5,7} r1 {2,4,7} r2 {0,2,6} r3 {3,6,7} r4 {0,1,5} r5 {3,4,5} r6 {1,3,6} r7 {0,1,2}. Automorphism group order 2.
Done: 25 gates found in several ways (tools/rect_prod_ls.py in 1 min; tools/layered_sat.py 8 8 525294032877098160 16 5 in 4 min).
Unfinished at 24 (all with the default symmetry breaking SB=1): layered (15,5) cadical 30 min, maplechrono 30+ min;
(13,6) 40 min; (17,4) 40 min; VG=1 (14,5) 40 min. rest_sat with fixed (x0|x1|y0|y1)&(x4|x7|y4|y7) + 16 new gates: 30 min.
Full promise_sat rep 8 8 ... 24 (4M clauses): 2 min only, killed.
Files: work/2026-11-30T0000Z/L-meta-20290/ (skel.lean, *.out, T25.lean = emitted 25-gate test file that builds).
Next step: if one of the 24-gate shapes becomes SAT, `python3 tools/emit_lean.py L_meta_20290 skel.lean "<gates>" 16` > the fork file,
tools/pnp.sh check, submit. Ideas not tried: stronger OR-layer symmetry breaking (distinct gate sets, lex order of independent
gates), 2 masked groups (VG=2, (13,5)), runs of several hours, cube splitting on the first product. 24 may not exist.
