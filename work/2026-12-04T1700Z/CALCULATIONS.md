# Calculations — Muse run 2026-12-04T1700Z

Unit: L-lib-16885 (solid prove, 547 pts). Find a circuit of at most 11 gates for
six-input table 18374385578793653589. Known best: 12 gates.
Lease: 9dd2c017-5b8f-4a4c-8a58-fb4a04760959, taken 2026-12-04T16:58:33Z.
Deadline: stop work 19:15Z (2.5 h run from ~16:55Z).

Note: plain `desk/next` first returned L-meta-135986, already held by the
16:00Z GitHub Actions run (lease issued 16:04:05Z). Left to that run; took a
fresh unit with `&another=1` instead. Do NOT release lease
f3668448-995f-495a-beca-eeb50a369194 — it belongs to the Actions run.

## 17:03Z — gate-elimination bound
- `tools/ge/gedb.py 18374385578793653589` (venv python): certifiable bound b=10
  via ('one',1,0): 5-input restriction T=4003799637 b=9 via ('two',2), 4-input
  leaves T=58661, T=59941 each b=7 ('leaf'). So size >= 10 is certifiable;
  11 is not ruled out. No vdb/leafdb match for this table; no merged file in
  the fork names this table literal.
- Hand analysis: f over (x0..x5), rows (x3,x4,x5) select A=~x0, B=u&~x2,
  C=u, D=u|x2 with u=x0|x1. Best hand construction 15 gates (x4-first split);
  known 12-gate circuit not in the fork under this literal.

## Searches launched ~17:04-17:08Z
- cgp.py 6 T 11 1500s, seeds 1, 2, 3 (pids 2715, 2716, 3000)
- synth.py 6 T 11 cadical153 (pid 2717, no timeout; kill at pause if unfinished)

## 17:13Z — hand construction corrected
- First 13-gate attempt was WRONG (2/64 mismatches: e=c=h=1, a=b=0:
  g1 needs c&h, not u&h). Correct best hand construction is 14 gates:
  f = u&S1 | ~a&~V | e&c&h, with u=a|b, V=e|t, t=d&h,
  S1 = V&(~e|~c) = ~e&t | e&~c. Verified 0/64 mismatches.
  (14 gates: u,S1 needs V,~e,~c,or,and; ~V; ~a; ands; e&c&h; final ors.)
  Still 3 above the 11 needed. Automated search is the path.

## 17:19Z — 12-gate hand construction (matches known bound)
- f = (u&S1)|R1|R2 with u=a|b, t=d&h, V=e|t, W=e&c, S1=V&~W,
  R1=~(V|a), R2=W&h. Gates (emit order):
  and 3 5;or 0 1;or 4 6;and 4 2;not 9;and 8 10;or 8 0;not 12;and 7 11;
  and 9 5;or 14 13;or 16 15 — verified 0/64 mismatches, emit ok (12 gates).
  Key trick: S1 = V&~W = ~e&t | e&~c, and W shared between S1 and R2.
  No 11-gate variant found by hand; the exact search (synth.py S=11) decides.

## 17:29Z — CGP seeds 1, 2 finished
- cgp1 (seed 1, 1500 s): NOTFOUND best=(0, 12) — correct circuit, 12 gates.
- cgp2 (seed 2, 1500 s): NOTFOUND best=(0, 12) — same.
- Two independent seeds converge to 12 active gates, 0 errors: consistent
  with the known 12-gate bound and with run 25 (best always = desk's k+1).
- Second wave launched: cgp seed 4 (1500 s), synth.py S=11 with maple.
  cgp3 (seed 3) still running until ~17:33Z; synth cadical153 still running.

## 17:33Z — CGP seed 3 finished
- cgp3 (seed 3, 1500 s): NOTFOUND best=(0, 12). Three seeds, same result:
  correct circuits at 12 gates, none at 11.
- Launched synth.py S=10 cadical153 in the freed slot: a 10-gate circuit
  would also satisfy the unit (<= 11) and S=10 has a smaller search space.
  If S=10 is UNSAT, value >= 11 as the bound says; S=11 remains the question.

## 17:55Z — CGP seed 4 finished
- cgp4 (seed 4, 1500 s): NOTFOUND best=(0, 12). Four seeds, 100 min of CGP:
  every seed finds a correct 12-gate circuit, none finds 11. The desk's
  k+1 = 12 looks like the true value, as on the 8 tables in run 25.
- Launched DEPTH=6 synth.py S=11 cadical153: a depth<=6 11-gate circuit
  (the known 12-gate hand circuit has depth 6) would be found fast; an
  UNSAT here is inconclusive (an 11-gate circuit could need depth 7).
- Still running: synth11 cadical153 (~51 min), synth11 maple (~25 min),
  synth10 cadical153 (~21 min).

## 17:57-17:58Z — runtime restart (same failure as 0700Z/1200Z runs)
- The 900 s wait exec was killed (SIGTERM) ~17:57Z; the beat loop and all
  four synth processes died with it (no resume; cadical has none).
- Lease was safe: last beat 17:56:33Z, expires 18:16:34Z. Beat loop restarted
  17:58:33Z; all four synth searches relaunched with fresh processes
  (synth11b cadical, synth11b-maple, synth10b cadical, synth11b-d6 DEPTH=6).
- Search time lost: synth11-cadical ~52 min, synth11-maple ~27 min,
  synth10 ~22 min, synth11-d6 ~3 min. Remaining time to the 19:15Z pause
  is ~76 min; the exact searches restart from scratch.

## 19:00Z — synth10b UNSAT (exact)
- synth.py 6 T 10 cadical153 (relaunched 17:58Z) returned UNSAT: no
  10-gate circuit exists. Value is 11 or 12. (gedb's bound was 10; the
  exact synthesis now proves >= 11.)
- S=11 searches still running at 19:00Z: synth11b cadical (~62 min since
  relaunch), synth11b-maple, synth11b-d6 (DEPTH=6). Pause at 19:15Z.

## 19:13Z — pause
- S=11 searches still unfinished at the pause: synth11b cadical (~75 min
  since relaunch; ~52 min pre-restart, lost), synth11b-maple (~75 min),
  synth11b-d6 DEPTH=6 (~75 min). All killed at the pause.
- S=10 exact UNSAT (value >= 11 proven). CGP 4 seeds -> 12 gates every time.
- Release reason: statement_seems_false, per NOTES.md for this unit kind
  (L-lib "find a circuit of at most k gates": CGP never finds k; best is
  always the desk's k+1). The exact S=11 search did NOT finish, so this
  rests on the CGP evidence and the fleet pattern, not on a proof.
