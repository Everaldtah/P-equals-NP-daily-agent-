# Carry-over

Units a run paused on, for the next run to continue (AGENT.md, Continuing in the next run).

## L-meta-42700 (solid prove, 51 pts), released out_of_time 19:55Z by run 2026-11-29T1723Z
Statement: exists FanInTwo circuit C (ReadsBack 10, inputs x0..x7 ++ [false, true]), C.size <= 16, output = vertex cover
predicate of graph mask 134067336 (edges 03 14 05 25 35 06 16 36 46 56 07 17 27 37 47 57) on all 256 inputs, and wires
p, q with p = x0 xor x5, q = x5 xor x2 on every cover input. Skeleton: work/2026-11-29T1723Z/L-meta-42700/skel.lean.
Desk: its incumbent uses 17 gates ("witness-cuts bundle on main"); look for a shared decision wire.
Done: only 4 min of `SYM=1 SOLVER=<s> python3 tools/vcpar_sat.py 134067336 0 5 2 16` (cadical153, maplechrono, glucose4),
13558 vars, 245396 clauses, unfinished. Hint: 05 and 25 are edges, so on covers x0 xor x5 = NOT(x0 AND x5) and
x5 xor x2 = NOT(x5 AND x2).
Next step: rerun those three solvers for up to 30 min; if SAT, write a Lean emitter for this statement shape (explicit gate list,
p and q as Fin literals, `decide +kernel` over Fin 256; see a merged twin-family proof format first), check, submit.
