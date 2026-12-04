# Muse run 2026-12-04T1700Z — L-lib-16885 (solid prove, 547 pts)

Statement: PEqualNP.MetaComplexity.HasCircuitSize 6
(fun x : Fin 6 -> Bool => (18374385578793653589 : Nat).testBit
(PEqualNP.MetaComplexity.tableIndex x)) 11.
Find a circuit of at most 11 gates for six-input table 18374385578793653589.
Known best: 12 gates.

Lease: 9dd2c017-5b8f-4a4c-8a58-fb4a04760959, taken 2026-12-04T16:58:33Z,
beat every ~200 s by work/2026-12-04T1700Z/beat.sh.
Deadline: stop work 19:15Z (2.5 h run from ~16:55Z).

Note: plain `desk/next` first returned L-meta-135986, already held by the
16:00Z GitHub Actions run (lease issued 16:04:05Z). Left to that run; took a
fresh unit with `&another=1`. Do NOT release lease
f3668448-995f-495a-beca-eeb50a369194 — it belongs to the Actions run.

## Work
- Gate-elimination bound (tools/ge/gedb.py): certifiable b=10 (5-input
  restriction T=4003799637 b=9; 4-input leaves T=58661, T=59941 b=7). So
  size >= 10 is certifiable; 11 is not ruled out. No vdb/leafdb match.
- Hand construction: 12-gate circuit (matches known bound), verified 0/64:
  and 3 5;or 0 1;or 4 6;and 4 2;not 9;and 8 10;or 8 0;not 12;and 7 11;
  and 9 5;or 14 13;or 16 15. Key: S1 = V&~W with V=e|t, W=e&c, t=d&h.
  No 11-gate variant found by hand.
- Searches (venv python, 4 CPUs shared with this cell's 1.5-CPU limit):
  cgp.py 6 T 11 1500s seeds 1,2,3 (from ~17:04/17:08Z); synth.py 6 T 11
  cadical153 (from ~17:04Z, no timeout).
- Pipeline dry run: emit_hcs_table.py writes the proof file and checks the
  table in Python; a 14-gate test file was built with lake to validate the
  path (build still running at 17:22Z — slow under CPU contention).

## Outcome
- No result. Released statement_seems_false 19:14:24Z (desk confirms
  live: false). No pull request.
- Evidence: 4 CGP seeds x 1500 s all NOTFOUND best=(0, 12) — correct
  12-gate circuits, none at 11. Exact synthesis: S=10 UNSAT (value >= 11
  proven); S=11 unfinished (cadical ~52 min pre-restart + ~75 min
  post-restart; maple and DEPTH=6 variants also unfinished).
- Hand work: a 12-gate circuit verified 0/64 (gates in CALCULATIONS.md);
  gate-elimination bound 10. No 11-gate circuit found by any method.
- Runtime restart ~17:57Z killed the beat loop and all four synth
  searches (no resume); lease stayed live (last beat 17:56:33Z), beat loop
  restarted 17:58:33Z, searches relaunched. ~1.5 h of search lost.
- The exact S=11 search did NOT finish, so the release rests on the CGP
  evidence and the fleet pattern (NOTES.md run 25), not on a proof.
- Note for the next run: the desk's plain `next` first returned
  L-meta-135986, held by the 16:00Z Actions run — use `&another=1` when
  that happens, and never release that lease (f3668448...).
