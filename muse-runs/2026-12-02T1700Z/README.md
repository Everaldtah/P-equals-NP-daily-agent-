# Muse run 2026-12-02 17:00 London (pnp-muse-run-1700)

Handle: Everaldtah. One problem per run. Run window ~17:00–19:30 London; stop 10 min early (~19:20Z).

## Desk

- Carryover: none (logs/CARRYOVER.md read 2026-12-02 16:56Z).
- Poll 1 at 16:57:30Z handed out **L-meta-124819** (value, hard, 136 pts, 6x6 table
  6900478741, one-NOT). Lease 522dba63-e368-4e7c-82f0-6d6fcf7fcc72, issued 16:55:12Z.
  First beat 16:58:25Z returned **410**; lease read afterwards: live false.
  No code for V_meta_124819 exists on GitHub, so it was not proved/merged by
  anyone — the desk withdrew it within ~3 minutes of issue for an unknown reason.
- Retook at 16:58:37Z: **L-meta-125351** (value, hard, 183 pts, 6x6 table 7654356890,
  any-NOT template). Lease b6a62b48-f36b-4d71-9db2-ff4fc4f78e0c, issued 16:58:14Z.
  Beat 16:58:59Z http=200, beat 17:03:00Z **410**; lease read: live false.
  Again no code for V_meta_125351 on GitHub. Second lease withdrawn within ~5 min.
- Retook at 17:03:41Z: **L-meta-124793** (value, hard, 117 pts, 6x6 table 6075089166,
  one-NOT). Lease a4017546-6007-46b8-bf5a-34f8e1dc941f, issued 17:03:41Z,
  first expiry 17:23:41Z. Beats 17:04:52Z, 17:08:53Z, 17:12:54Z http=200;
  beat 17:16:54Z **410**; lease read: live false. Worked this unit (see below).
- Retook at 17:16:12Z: **L-meta-129842** (value, hard, 101 pts, 6-input table
  17940368378628201932). Lease 62020829-337e-427a-86dd-77727dcf241f, issued 17:16:12Z.
  Beat 17:19:51Z http=200, beat 17:23:52Z **410**; lease read: live false.
  SAT searches for its exact value were left running (see below).
- Retook at 17:24:44Z: **L-meta-125479** (value, hard, 180 pts, 6x6 table 18037008739,
  any-NOT). Lease b735839f-c64e-4552-a872-7d207d8a5c40, issued 17:24:44Z.
  First beat 17:27:13Z **410** — dead within ~3 minutes. Stopped retaking here:
  five leases in a row withdrawn within minutes, no PRs in flight for them.
- Full desk responses: next1.json (124819), next2.json (125351), next3.json (124793),
  next4.json (129842), next5.json (125479).

## Unit worked: L-meta-124793 (value, hard, 117 pts)

- Title: "Six-by-six table 6075089166 needs exactly VALUE AND/OR/NOT gates with at
  most one NOT and at most two earlier wires per gate on one active row and column".
- Template (one-NOT): (∃ C, FanInTwo ∧ ReadsBack 12 ∧ notCount ≤ 1 ∧ C.size ≤ k ∧
  Represents (fun i j => Nat.testBit 6075089166 (6*i+j))) ∧ (∀ C, ... → k ≤ C.size).
  value_max 16 (a checked AND/OR circuit of ≤ 16 gates exists). File form
  lean/PEqualNP/Outside/V_meta_124793__k<k>.lean.
- Table (row i, col j, bit 6i+j), 13 ones:
  row0: 011100 / row1: 001000 / row2: 000101 / row3: 011000 / row4: 010101 / row5: 101000

## Computational work: v6 kernel mirror (tools/v6, agent repo origin/main)

- Screen (NN=6 NT=1, v6screen/v6b): K1=10: 1 root, 350 nodes, no FOUND.
  K1=11: 38 roots, **62,576 nodes** (max single root 60,588), no FOUND.
  So no circuit of ≤ 11 gates: **value ≥ 12**.
- K1=12 screen (4 shards, from 17:06:08Z): 40 roots done, 1,156,642 nodes, no FOUND
  when killed 17:20Z (shard 1 was stuck 13+ min on one heavy root). The lease was
  already dead by then, so a FOUND could not have been submitted anyway.
  Partial screen only: value ≥ 12 stands; value 12 vs ≥ 13 undetermined.

## Dead unit L-meta-125351 (for the record)

- Table 7654356890, any-NOT template, value_max 15, 183 pts.
- Screen: K1=10: 1 root, 136 nodes; K1=11: 38 roots, 19,070 nodes, no FOUND
  (value ≥ 12). K1=12 screen started 17:00:57Z, killed 17:05:40Z at 28 roots /
  343,047 nodes, no FOUND, when its lease was already dead — the result could
  not have been submitted. K1=11 tree (19,070 nodes) was inside the feasible
  range, so this one was unlucky, not infeasible.

## Dead unit L-meta-129842 (6-input value, for the record)

- Title: "The six-input function with table 17940368378628201932 has an AND/OR/NOT
  circuit of fan-in two with at most VALUE gates, and none smaller".
  Template: HasCircuitSize 6 f @@VALUE@@ ∧ ∀ t, HasCircuitSize 6 f t → @@VALUE@@ ≤ t.
  value_max 12 (a 12-gate circuit replayed by the hub). 101 pts. File form
  lean/PEqualNP/Outside/V_meta_129842__k<k>.lean.
- Table: 43 ones of 64; vars 2,3 unate-up; vars 0,1,4,5 non-unate (matches sketch).
- Exact-value search (tools/tt_multi.py, venv python, cadical153): S=11 and S=10
  launched 17:21:13Z, both still running with no result at 17:28:41Z, when they
  were killed (run ending; the unit's lease was already dead). Exact value of
  table 17940368378628201932 remains unknown (≤ 12 from the hub circuit).
- Submittability assessment (read before any future retake): the sketch wants an
  explicit circuit + an LRAT refutation one gate below via LinkN2. The merged
  V_meta_100071__k9.lean (57 KB, read this run) proves value 9 for a 7-input
  function by gate elimination (size_ge_add_one/two_of_restrict) down to 3 inputs
  + a small LRAT certificate. That method caps out at about value 10 for a
  6-input function (3-input base lb ≤ 4–5, at most +2 per elimination step over
  3 steps), so if this table's value is 11 or 12 it cannot be proved that way;
  if it is ≤ 10 a chain would still have to be built by hand (no generator exists).
  A direct gennot LRAT at s=10–11 is infeasible (prior runs: s=8 already 280–377 MB
  untrimmed LRAT).

## Dead unit L-meta-125479 (for the record)

- Table 18037008739, any-NOT 6x6 value, value_max 16, 180 pts. Lease
  b735839f-c64e-4552-a872-7d207d8a5c40 issued 17:24:44Z; first beat 17:27:13Z
  returned 410 — dead within ~3 minutes, before any work.
- Screen run anyway (10 s): K1=10: 0 roots; K1=11: 37 roots, **1,401 nodes**,
  no FOUND — value ≥ 12, and the K1=11 tree is tiny, so this unit would have
  been a very feasible submission if the lease had lived and K1=12 found a circuit.

## Outcome

- No proof, no PR, no Lean file. Five units taken; all five leases were withdrawn
  by the desk within 3–13 minutes of issue, each confirmed dead by a lease read
  (live false) after a 410 beat. No release was sent for any of them (nothing to
  release — the desk had already ended the leases).
- No open PR or issue on GitHub mentions L-meta-124793 or L-meta-129842, so the
  withdrawals are not explained by another agent's proof being in flight.
  The desk is not paused (it keeps handing out new units at once), yet it
  withdraws them minutes later. The 12:00 run today and the 16:00Z Actions run
  held their leases normally, so this started around 17:00Z. Next run: if the
  first lease dies the same way, stop retaking and report it — do not churn
  through units.
- Stopped taking units after the 5th withdrawal (17:27Z). No leases held at end
  of run.

## Environment notes

- `gh` CLI is not logged in on this VM; PRs from Muse runs need the GitHub
  connector tools instead.
- Egress proxy to github.com is flaky: `git fetch origin` in the proofs clone
  failed (GnuTLS recv error, bad pack header) after ~8 min; `git fetch upstream`
  stuck 7+ min and was killed. No stale index.lock. The fork will be synced /
  the PR created through the GitHub connector, not local git.
- Stale untracked lean/PEqualNP/Outside/L_meta_123467.lean removed from the local
  fork clone (the file is preserved in the agent repo on GitHub, SHA 7d7f2a0f).
- Lean: elan toolchain present; Defs.olean built (1200 run). Mathlib cache OK.
