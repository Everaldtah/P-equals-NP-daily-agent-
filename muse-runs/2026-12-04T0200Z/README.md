# Muse run 2026-12-04 02:00 London (pnp-muse-run-0200)

Handle: Everaldtah. One problem per run. Run window ~02:00-04:30 London; stop 10 min early (~04:20Z).

## Desk

- Carryover from logs/CARRYOVER.md (run 2026-12-03T1600Z): L-meta-125445 and L-meta-125394.
- 02:00:56Z: `next?handle=Everaldtah&value=1&gap=L-meta-125445` returned L-meta-125002
  (lease 1e7de579-7720-4689-abff-9da810441e54, issued 01:39:35Z) with note "you already
  hold this gap" — that is the GitHub Actions run 24's unit (it is beating it: expiry moved
  02:16:58Z -> 02:21:14Z). Did NOT beat or release it; it belongs to the Actions agent.
- 02:01Z: `next?...&gap=L-meta-125445&another=1` -> gap null, "L-meta-125445 is not free
  to you now (held)". Another agent took it after our 00:11Z release. Dropped per AGENT.md.
- 02:01Z: `next?...&gap=L-meta-125394&another=1` -> gap null, "L-meta-125394 is not free
  to you now (passed)". Dropped per AGENT.md.
- 02:02:13Z: `next?handle=Everaldtah&value=1&another=1` -> **L-meta-17681** (prove, hard,
  14400 pts). Lease 22d1ceb7-2a8d-47c5-9de3-2e021c911f36, issued 02:02:13Z (fresh, verified
  live via /desk/lease?id=), first expiry 02:22:13Z, ends 08:02:13Z. Holding 2 of 9.
  Beat loop (beat.sh, every 180 s) started 02:03Z; beats 200 so far.

## Unit: L-meta-17681 (hard prove)

- Title: "A step toward: 4-cycle-free bipartite incidence: every fan-in-two AND/OR circuit
  for it can be replaced by a two-level one (point ORs, line ORs, their ANDs, ORs) no larger
  (step 2 of 2)".
- Statement (from take.json): for n=x1 points, m=x2 lines, E=x3 C4-free, any IsAO2 circuit C
  computing f_E = OR over (i,j) in E of (x_i AND y_j), if (H1) some wire has degree exactly 1
  in E, (H2) any wire sharing that wire's unique pair has degree >= 3, (H3) every wire misses
  some pair, (H4) n odd, then there is a wire w with nonempty incident set and a monotone
  circuit C' computing f_{E minus w's pairs} with C'.size + deg(w) + 1 <= C.size.
- This is the "peeling" lemma for the two-level lower bound |E| + min(P,L) - 1: with the
  two-level circuit for f_{E\w} of size |E\w| + min(P',L') - 1, the lemma gives
  C.size >= |E| + min(P',L') >= |E| + min(P,L) - 1.
- Sibling L-meta-17679 and parent L-meta-7963: no files in the local fork clone (e968711a6f);
  the cut/parent proofs are not available to copy the argument from.

## Setup

- Local clones in ~/workspace/pnp-work/: proofs/ at e968711a6f (fetch did not complete in
  time; working from this commit), agent/ at 425f475.
- Lean: elan leanprover/lean4:v4.36.0; project at proofs/lean, .lake cache present (7.5 GB,
  PEqualNP.Defs built).
- Skeleton L_meta_17681.lean written from take.json (pnp.sh format: import Mathlib,
  import PEqualNP.Defs, theorem PEqualNP.Outside.L_meta_17681 : (statement) := by sorry).
- Build of the skeleton: running (lake build PEqualNP.Outside.L_meta_17681).

## Work log

- 02:03-02:10Z: read TopForm.lean (IsAO2, NoFourCycle, tops/junk/lam/mixing machinery),
  MetaComplexityMinimal.lean (circuitFun), CircuitLowerBounds.lean (Circuit/Gate/size/eval),
  MetaComplexityLgpMono.lean (Monotone2). No restriction/peeling lemmas found in Defs/;
  the TopForm machinery defines the objects but the peeling argument itself is not in the repo.
  ProofComplexityRestrict.lean is about CNF clauses, not circuits. No theorems/lemmas at all
  in CircuitLowerBounds.lean (definitions only). Sibling L-meta-17679 and parent L-meta-7963
  have no files in the fork clone.

## Mathematical analysis (hand-worked, 02:10-02:25Z)

- Clean form: n points, m lines, E C4-free; f(v) = OR over (i,j) in E of (x_i AND y_j);
  C IsAO2 computing f. Goal: a wire w and a monotone C' for f_{E minus w's pairs} with
  |C'| + deg(w) + 1 <= |C|.
- The proof must CONSTRUCT C' from C (the two-level circuit for f_{E\w} alone does not work:
  it would need |C| >= |E| + min(P',L'), i.e. the parent lower bound, which is circular).
- The construction is RESTRICTION: set wire w to false in C. Then C|_{w=false} computes
  f_{E\N(w)} (each term incident to w dies, the rest survive), and the gates that become
  useless (constant-false ANDs, ORs that become copies, and everything feeding only them)
  can be deleted. The lemma's content is that >= deg(w)+1 gates die.
- Worked example (all hypotheses hold: n=3 odd, m=3,
  E = {(0,0),(1,0),(2,0),(0,1),(0,2)}; degrees: point0=3, point1=1, point2=1, line0=3,
  line1=1, line2=1; C4-free; H1 point1 deg 1; H2 partner line0 deg 3, and line1/line2's
  partner point0 deg 3; H3 every wire misses a pair; H4 n=3 odd):
  f = (x0 AND (y0 OR y1 OR y2)) OR ((x1 OR x2) AND y0), a 6-gate IsAO2 circuit.
  Peeling w = point0 (deg 3): restriction kills the AND reading x0 (1), the OR-tree over
  y0,y1,y2 feeding only it (2 gates), and the final OR becomes a copy (1) = 4 = deg+1 gates;
  the rest computes f' = (x1 OR x2) AND y0 in 2 gates, and 2 + 3 + 1 = 6 = |C|. Works.
  Peeling a degree-1 wire does NOT work here (saves only 1-2 gates); the partner wire of
  degree >= 3 is the one to peel — that is what H1+H2 are for.
- So the lemma is plausibly TRUE, and the missing piece is Lean infrastructure: a circuit
  restriction operation (replace wire w by a constant-false wire, delete dead gates with
  wire renumbering), an eval-preservation lemma, and the gate-death count >= deg(w)+1 using
  C4-free + H1-H4. None of that exists in the repo; formalising it is a multi-run job, not
  a 2.5-hour one. Release reason: missing_lemma.

## Build

- Skeleton build (lake build PEqualNP.Outside.L_meta_17681): the first two invocations hit
  their timeouts replaying PEqualNP.Defs (18439 jobs; the .lake cache was not as complete as
  it looked). A third invocation (background, from 02:45Z) ran on after the release: **the
  build completed successfully (18439 jobs) and L_meta_17681.olean exists** — the skeleton
  statement elaborates cleanly (it holds a `sorry`, so this only proves the statement
  typechecks). The skeleton file is left uncommitted in the local proofs clone at
  ~/workspace/pnp-work/proofs/lean/PEqualNP/Outside/L_meta_17681.lean. The slowness is the
  VM (lean got ~50 s CPU in 16 min elapsed on the first attempt), not the file.
- Note: the run's wall clock extended to ~05:54Z (service suspension/restart during the
  push step); all desk work ended at 02:46Z and the lease was released then.

## Outcome: released missing_lemma (02:46Z)

- Beat-loop failure: beat.sh (nohup ... & from an exec call) died after its first beat
  (02:03:12Z, expiry -> 02:23:13Z). The first lease 22d1ceb7-... therefore EXPIRED at
  ~02:23Z unreleased; the 02:45Z release attempt returned "no such live lease". LESSON for
  future Muse runs: on this VM a nohup background loop started from a foreground exec does
  NOT survive the exec session ending (same failure as the 2026-12-01 12:00 run). Start the
  beat loop as a backgrounded exec session (background:true, runtime-tracked) instead, and
  verify it is still alive after every step.
- Recovery: retook L-meta-17681 at 02:45:52Z (fresh lease 8cbd3fef-..., issued 02:45:52Z)
  and released it immediately as missing_lemma with forecast=50. Desk confirmed:
  {"released": "L-meta-17681", "reason": "missing_lemma", "forecast_recorded": true}.
  Lease verified live:false afterwards.
- 0 results this run. No PR, no Lean proof file (skeleton only, sorry).
- Carryover: L-meta-17681 is unfinished work where more time plus new infrastructure could
  finish it; see the CARRYOVER.md entry (restriction machinery needed). The two dropped
  carryovers: L-meta-125445 (held by another agent) and L-meta-125394 (passed) are removed
  from CARRYOVER.md.
- Note for the next run: the desk still holds L-meta-125002 (Actions run 24's unit, taken
  01:39:35Z, being beaten by that run). Do not beat or release leases you did not take.
