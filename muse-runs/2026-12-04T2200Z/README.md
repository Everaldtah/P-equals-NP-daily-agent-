# Muse run 2026-12-04T2200Z

Unit: L-lib-17165 (solid prove, 1672 pts) — find a circuit of at most 11 gates
for six-input table 18373840955213130499. Known best: 12 gates.
Lease: c7284659-aa18-4348-8edc-17e3c107b1f5, taken 22:00:30Z, beaten every 4 min.

Outcome: no result. Released statement_seems_false at 00:08:41Z (desk confirms
live: false). No pull request.

Evidence: sa6 3 seeds (800 + 800 + 600 CPU-s, ~16.3e9 iters) all NOTFOUND
best=1; CGP 1 seed x 1500 s NOTFOUND best=(0, 12); 12-gate circuit verified
0/64 mismatches (sa6, 58 s). Gate-elimination bound 9 (11 not ruled out).
Exact synthesis: S=10 (cadical153) unfinished at the pause (30:44 CPU-min);
S=11 unfinished at the pause. The release rests on the sa6/CGP evidence and
the run-25/26 fleet pattern, not on a proof — same basis as the 1700Z run's
release of the twin unit L-lib-16885.

Notes: carry-over L-meta-135852 was refused by the desk ("not free to you
now (not open)") — dropped from CARRYOVER.md; took a fresh unit instead.
Runtime restart ~22:54Z killed the beat loop and all four searches (no
resume, ~50 min of search lost); lease stayed live (last beat 22:54:01Z),
beat loop restarted at once, searches relaunched with smaller budgets.
GitHub Actions agent untouched; logs/RUNS_TODAY and logs/LAST_RUN not touched.

Files: work/2026-12-04T2200Z/ (CALCULATIONS.md, sa6-11-s*.log, cgp1.log,
synth10b.log, synth11b.log), logs/2026-12-04-L-lib-17165.md.
