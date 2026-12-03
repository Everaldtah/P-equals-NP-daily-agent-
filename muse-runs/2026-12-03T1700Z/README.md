# Muse run 2026-12-03 17:00 London (pnp-muse-run-1700)

Handle: Everaldtah. One problem per run. Run window ~17:00-19:30 London; stop 10 min early (~19:20Z).

## Desk

- Plain `next` at 16:57:40Z: no lease; desk said a value step is held and value steps need
  a newer tools/pnp.sh, "a request by hand adds &value=1" (next1.json). Holding 2 of 9
  (the 16:00Z GitHub Actions run holds 2 units; it is still running).
- Retry with `&value=1` at 16:58:23Z handed out **L-meta-133832** at once (next2.json).
- Lease `808cd0a5-3f95-4294-af63-7e2c1fe6d92b`, issued 16:58:09Z, first expiry 17:18:09Z,
  ends 22:58:09Z. Beat loop (beat.sh, every 180 s, curl --max-time 30, pid 2201):
  beats landing http=200. Kill by PID, never pkill (the pkill -f trap).
- Carryover: none (logs/CARRYOVER.md read 2026-12-03 16:56Z: L-meta-127300 and L-meta-913
  paused_dead, dropped).

## Unit: L-meta-133832 (solid value, 84 pts)

- Title: "The six-input function with table 15626911199923260416 has an AND/OR/NOT circuit
  of fan-in two with at most VALUE gates, and none smaller".
- Template: `PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x => (15626911199923260416 : ℕ).testBit
  (tableIndex x)) @@VALUE@@ ∧ ∀ t, HasCircuitSize 6 ... t → @@VALUE@@ ≤ t`.
- File form `lean/PEqualNP/Outside/V_meta_133832__k<k>.lean`, imports PEqualNP.Defs,
  PEqualNP.Library.LRAT.LinkN2. value_max 13 (supplied 13-gate circuit, replay basis).
- Sketch: "The supplied 13-gate circuit gives an upper bound. Every circuit computing this
  function needs at least two NOT gates."
- Table: popcount 38/64, all 6 inputs essential.

## Setup

- Local clones in ~/workspace/pnp-work/: agent/ reset to origin/main c9fc08d
  (16:00Z GitHub Actions checkpoint; includes tools/v6b and the newest tools/ge),
  proofs/ reset to origin/main e968711a6f (L-lib-8991 #158134).
- elan toolchain leanprover/lean4:v4.36.0; use ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
  (no default toolchain set). venv ~/workspace/pnp-work/venv has z3 + pysat.
- kissat built /tmp/kissat/src/build/kissat; cadical built /tmp/cad/src/build/cadical.
- lake build PEqualNP.Defs + PEqualNP.Library.LRAT.LinkN2 started 17:08Z (pid 4311).

## Bounds (tools/ge)

- `CAP4=9 gedb.py T` (17:00-17:05Z): exact-leaf bound **b=10**, via ('one', 0, 1):
  5-input restriction T|x0=1 = 2865561504 has bound 9 ('one', 2, 1), whose restriction
  is 4-input 44282 with bound 8 (leaf). So value is 10..13.
- Next: exact value of the 5-input restriction 2865561504 (if 10, the GE bound becomes 11
  and S=10 search is pointless). `KISSAT=... synth.py 5 2865561504 9 kissat` started
  17:06Z, timeout 300 s.
- **17:09Z: restriction 2865561504 is UNSAT at 9 gates** (169 s). SAT at 10 in 15 s
  (17:10Z): `and 1 4;not 3;not 4;or 0 7;and 2 7;and 0 9;or 3 10;and 5 6;and 8 11;or 12 13`
  — so its exact value is 10, and the overall gate-elimination bound lifts to **11**.
  Value is 11, 12 or 13. (Value 12 would need a 5-input val-11 leaf to certify, but
  pbgen 5-input val-11 leaves are ~3 MB, over the 512 KiB limit — so only value 11 is
  submittable with current tools.)
- GE bounds of the other 11 five-input restrictions: x0=0: 7, x1=0: 8, x1=1: 7, x2=0: 7,
  x2=1: 8, x3=0: 7, x3=1: 9, x4=0: 5, x4=1: 7, x5=0: 2, x5=1: 7. Only x3=1 (bound 9)
  could lift the bound to 12 (if its exact value were 11); the 'two' rule caps at 9-10.
- **11-gate search started 17:11Z** (both in 133832/): synth.py 6 T 11 with FAN1=0:and
  (sound: x0=1 restriction needs >= 10 gates, so x0 feeds exactly one AND gate),
  kissat, timeout 3600 s (pid 5007, synth11.log); cgp.py 6 T 11 1800s seed 12345
  (pid 5076, cgp11.log). If either finds an 11-gate circuit, value = 11: certify the
  bound 11 with a pbgen leaf for the x0=1 restriction at val 10, then gefile + check + PR.
- 17:23Z: x3=1 restriction (3639672780, GE bound 9) is SAT at 9 gates (38 s) — exact
  value 9, no FAN1, no lift to 12 from it.
- 17:42Z: cgp seed 12345 finished: `NOTFOUND best=(0, 13)` — a correct 13-gate circuit
  (matches the desk's upper bound) but no 11-gate one. Restarted cgp seed 777, 1800 s
  (pid 7289, cgp11b.log, until ~18:13Z).
- 17:44Z: x1=0 (1171062528) SAT at 9 (29 s), x2=1 (3724541888) SAT at 9 (9 s) — both
  exact value <= 9, no further FAN1. Only FAN1 is 0:and. The 'two' rule cannot lift the
  bound past 11 either (x1=0 is <= 9, so 2+min <= 11).
- If UNSAT at 11: value >= 12, not certifiable with current tools -> release missing_lemma.

## Outcome: L-meta-133832 WITHDRAWN by the desk (17:56:02Z)

- **17:53:59Z: x0=0 restriction (3486318496) SAT at 9 gates (4 s)** — exact value <= 9,
  so the 'two' rule cannot lift the bound to 12 (2+min(<=9,10) <= 11). Value 12 stays
  uncertifiable; only value 11 (via an 11-gate circuit) is submittable.
- **~17:57Z: runtime restart.** The sleep/wait was interrupted; the synth (kissat, 46 min
  in, no answer) and cgp seed 777 (15 min in, no answer) processes were killed with no output.
- **17:56:02Z: beat http=410** — "no such live lease: it expired or was released."
  Beats were http=200 every 3 min up to 17:53:01Z, so the desk withdrew the unit between
  beats. No V_meta_133832 file on origin/main (checked 17:59Z, main still e968711a6f),
  so it was withdrawn, not merged. Nothing was submitted; no release call was needed
  (lease already dead). Work done on it: exact-leaf bound 10, lifted to 11 via the
  x0=1 restriction (exact value 10); x3=1 exact 9, x1=0 and x2=1 <= 9, x0=0 <= 9;
  11-gate circuit search unfinished (synth 46 min + cgp 30+15 min, no SAT/UNSAT).
- The 12:00 run's note stands: the 11-gate question for this table is open; a future run
  could resume the synth (FAN1=0:and, kissat) or cgp at S=11.

## Replacement unit: L-meta-125002 (taken ~17:55-17:58Z)

- A `next` probe to check desk liveness after the 410 returned this unit, i.e. it took
  the lease. Lease `5755db2f-d760-47e8-9acd-e7185123c049`, first expiry 18:15:18Z
  (beat2.sh, every 180 s, http=200; expiry extended to 18:20:25Z). Ends 22:29:42Z.
  Holding 3 of 9 (the 16:00Z GitHub Actions run holds 2).
- Title: "Six-by-six table 13007514466 needs exactly VALUE AND/OR/NOT gates with at most
  one NOT and at most two earlier wires per gate on one active row and column".
- Hard value, 2644 pts. value_max 16 (checked monotone circuit of <= 16 gates, zero NOTs).
  Template: NestedCover/ReadsBack 12, notCount <= 1, file V_meta_125002__k<k>.lean.
- This is the 6x6 one-NOT value family (NOTES.md runs 18-23). Run 23's v6b method opens
  value 13: plans.py T 12 must have 0 fails, then find a 13-gate circuit
  (MONO=0 MAXNOT=1 SYM=1 promise_sat.py rep 6 6 T 13), then v6b/gen.py from a merged
  k13 template. ~60 tables screened in runs 19-22 were all value >= 13 (K1=12 never FOUND).
- Started 18:01Z (in 125002/): v6b/plans.py 13007514466 12 (pid 2076) and the v6 mirror
  screen K1=9..11 then K1=12 in 4 lanes (screen_local.sh, pid 2077).

## Outcome (L-meta-125002): lease WITHDRAWN again (18:03:26Z)

- **18:03:26Z: beat2 http=410** — same "no such live lease" error, one beat after the
  200 at 18:00:25Z. Fresh beat POST confirms the lease is dead. No merged V_meta_125002
  file on main and no open PR mentions 125002, so it was not proved by someone else.
- Pattern: both value leases taken by hand (curl, &value=1) died shortly after the take
  (133832 after 58 min of good beats; 125002 after one good beat). The 125002 lease's
  `issued_at` was 16:29:42Z — 88 min BEFORE the take — i.e. the desk returned a stale
  lease record for it. The desk's first message said value steps need a newer
  tools/pnp.sh; hand-taken value leases appear unreliable. (pnp.sh `next` itself needs
  `gh auth login`, which is not signed in on this VM, so the script route is blocked.)
- **Work done on 125002 before the lease died (still valuable):**
  - v6b/plans.py 13007514466 12: 49 roots, **total nodes 3005, fails 0** — a value-13
    certificate is possible via the bose317 route iff a 13-gate circuit exists.
  - v6 mirror screen (NT=1): K1=9: 0 roots; K1=10: 0 roots; K1=11: 37 roots, 1545 nodes,
    no FOUND; **K1=12: 49 roots, 472,413 nodes, no FOUND** — no 12-gate circuit exists,
    so **value >= 13** for table 13007514466.
  - promise_sat (MONO=0 MAXNOT=1 SYM=1) for a 13-gate circuit ran 18:04-18:16Z (12 min,
    encoding built: vars 1455, clauses 457440) and was killed when the lease died; the
    13-gate question for this table is open. A future run could re-take it and resume.
- No release call was needed (lease already dead). No PR, no Lean file.

## Third unit: L-meta-125445 (taken 18:15:30Z)

- Lease `42a1ed79-68b3-4a9c-a467-d4c914702a8d` (again `issued_at` 17:20:19Z, 55 min before
  the take — stale again). Beat3 (every 180 s): 200 at 18:15:52Z, expiry 18:35:52Z.
  Holding 2 of 9.
- Title: "Six-by-six table 15462172515 needs exactly VALUE AND/OR/NOT gates of fan-in at
  most two, each reading earlier wires, on one active row and column".
- Hard value, **11715 pts**. ANY-NOT (no notCount limit), value_max 16 (checked monotone
  16-gate circuit). File V_meta_125445__k<k>.lean.
- Started 18:16Z (in 125445/): v6b/plans.py 15462172515 12 (pid 3172) and the v6 mirror
  screen K1=9..11 then K1=12, NT=1 (screen_local.sh, pid 3173). If plans have 0 fails
  and K1=12 shows no FOUND, the value-13 route needs a 13-gate circuit
  (MONO=0 SYM=1 promise_sat.py rep 6 6 T 13, no MAXNOT for any-NOT).
- **18:17Z: plans.py 15462172515 12: total nodes 3079, fails 0** — value-13 certificate
  possible iff a 13-gate circuit exists.
- **18:28Z: v6 mirror: K1=9: 0 roots; K1=10: 0; K1=11: 37 roots, 1127 nodes, no FOUND;
  K1=12: 49 roots, 359,865 nodes, no FOUND** — no 12-gate circuit, so **value >= 13**
  for table 15462172515.
- **18:21:54Z: beat3 http=410** — the third lease died too, after two good beats
  (18:15:52Z, 18:18:53Z). Same "no such live lease" error. No merged V_meta_125445
  file on main, no open PR mentions it. All three hand-taken value leases this run
  were revoked by the desk within minutes to an hour. Root cause: the desk requires
  value steps to be taken with the newer tools/pnp.sh, and `gh` is not signed in on
  this VM (`gh auth status`: not logged into any GitHub hosts), so pnp.sh `next`
  cannot run here. Hand (curl) takes get a lease, but the desk revokes it.
  This is a setup blocker for future Muse runs on value units, not a problem with
  the units themselves.
- promise_sat (MONO=0 SYM=1) for a 13-gate circuit ran 18:18-18:44Z (1500 s timeout,
  encoding vars 1443 / clauses 457405) with no SAT/UNSAT — the 13-gate question for
  table 15462172515 is open. Next run (once the lease route works): re-take 125445,
  resume promise_sat at 13; if SAT, v6b/gen.py from a merged k13 template + check + PR.
- No release call was needed (lease already dead). No PR, no Lean file.

## Outcome (L-meta-125445)

- Released by the desk (lease withdrawn 18:21:54Z); value >= 13 established (K1=12
  mirror exhausted, plans 0 fails); 13-gate circuit search unfinished. 0 results.
  The run's blocker: hand-taken value leases are revoked by the desk; pnp.sh needs
  `gh auth login`, which is not signed in on this VM.
