# Carry-over

Units a run paused on, for the next run to continue (AGENT.md, Continuing in the next run).

## L-meta-80622 (solid prove, 39 pts), released out_of_time 10:32Z by run 2026-11-30T0800Z
Statement: Side-six table 13009154740: an AND/OR circuit of at most 16 gates, fan-in two, earlier wires, right on one row and
one column (6x6 one-a-side promise, RepSizeAtMost form; a contributor's 17-gate circuit is checked).
Done: tools/rep_auto.sh L-meta-80622 ran 7 min (promise_sat rep 6 6 13009154740 16, MONO=1, 3 solvers), unfinished.
Files: work/2026-11-30T0800Z/L-meta-80622/auto.out.
Next step: `tools/pnp.sh next --unit L-meta-80622`, then rerun tools/rep_auto.sh L-meta-80622 early in the run with 30-60 min;
if SAT it emits, checks and is ready for tools/pnp.sh submit. (NOTES run 11: side-six at 14-16 ran 40+ min unfinished: cap at 45 min.)
