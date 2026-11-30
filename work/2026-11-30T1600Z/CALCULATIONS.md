# Calculations, run 2026-11-30T1600Z

- 16:10Z carryover L-meta-80622: desk refused (resting_after_expiry), dropped.
- 16:10Z L-clb-212 (¬∃ monotone ≤15 joint table 1981 + complement): lower bound, merged size-11 analogues are 260 KB certificates. Released missing_lemma.
- 16:11Z L-meta-60139 (one NOT saves nothing, 8 vertices): released missing_lemma (lower-bound certificate).
- 16:12Z L-meta-4282 (warmup refute of an "∃ x1 ∀ graphs" statement): released other.

## L-meta-115491 (solid prove 40 pts) and L-meta-115230 (solid prove 42 pts): mono7 positive twins
Statement: ∀ s, HasCircuitSize 7 f s → ∃ C Monotone2, C.size ≤ s ∧ C computes f, for
f = table 312259094634835315764325528921090091008 (115491), 311926108809197985990362472343096836224 (115230).
Method found: merged L_meta_115313.lean (97 KB) proves it by: monotone circuit of m gates; if C has a NOT gate,
binaryCost C (AND/OR gates) < size and a kernel search (searchN 0 K over 128 (true,false) pairs, K=m-3) shows
binaryCost >= m-1 even with free negations. Generator tools/mono7_cert.py reproduces 115313 (diff: only theorem order).
tools/andtype_exact.py n T S: exact SAT for the least number of AND-type gates ((a^p)&(b^q))^r (free NOT).
Test: parity3 needs 6 (5 UNSAT, 6 SAT); x0x1|x2 needs 2.
115491: min terms (bits x6..x0) 0001011 0001101 0001110 0011001 0101001 0110001 0110110 1001001; 49 true points.
 - tt_multi general (AND/OR/NOT counted) S=7: UNSAT (seconds). S=8: unfinished 4 min (glucose), killed.
 - tt_multi MONO=1 MINMAX=1 S=8 UNSAT (<3 min); S=10 SAT: and(4,5) or(3,7) or(2,4) and(1,2) or(6,9) or(0,10) and(8,12) or(1,5) or(11,14) and(13,15), out 16.
115230: min terms x0x1x2, x1x2x3, x0x1x4, x0x3x4, x0x1x5, x0x4x5, x0x4x6; 50 true points.
 - 115491: tools/mono7_cert.py with m=10 (K=7), default pairs (103 Hamming-1 boundary edges + 25 distance-2 pairs from
   minimal true points; 110 distinct points): `lake env lean` passes in 17 s, tools/pnp.sh check passes. PR 120340.
 - 115230: tt_multi MONO=1 MINMAX=1 S=11 SAT, S=10 SAT: or(1,6) and(0,7) and(0,5) or(2,9) or(8,9) or(3,11) and(1,10)
   and(0,4) or(13,14) and(12,15) out 16; S=9 unfinished 20 min (killed; the certificate shows it UNSAT).
   mono7_cert m=10 K=7: builds in 12 s; check passes. PR 120354.
 - Template timing: the merged 115313 file (regenerated, regen.lean) builds in 17 s, 3.4 GB RSS.
- 16:44Z L-meta-18723 (hard prove 219 pts, gate elimination at a degree-2 vertex for every circuit of every C4-free graph): research.
- 16:45Z L-meta-52305 (one NOT can shorten, refute, 8 vertices): released missing_lemma.

## L-meta-25014 (solid prove 51 pts): RepSizeAtMost 8x8 mask 14500150567228511850 (4-regular, 32 edges), <= 26 AND/OR gates
Rows (bit 8r+c): .1.1.11. / .11.1..1 / 1.1.1.1. / 1.1..1.1 / 1.111... / .1...111 / .1.111.. / 1..1..11. Desk holds 28.
 - rect_prod_ls.py 8 8 M 200000 seed 1,2,3: 28 within 45 s (seeds 2,3 stopped then).
 - layered_sat.py 8 8 M 15 6 and 17 5 (size 26) started 16:46Z.
- 16:47Z L-meta-17997 (PG(2,3) >= 64 lower bound step): released missing_lemma.
- 16:47Z L-meta-115222 (mono7 twin, table 311926108808576636045586368494093518848): mono7_auto: S=10 SAT (SAT [('and', 2, 3), ('or', 2, 5), ('or', 3, 5), ('and', 4, 8), ('or', 6, 9), ('and', 0, 10), ('or', 1, 12), ('or', 0, 7), ('and', 13, 14), ('and', 11, 15)] OUT [16]), certificate m=10 K=7 builds; PR 120467.
- 16:49Z L-meta-115330 (mono7 twin, table 312248725887021551887303963633644513920): mono S=11 SAT (SAT [('or', 1, 4), ('and', 0, 5), ('or', 2, 8), ('and', 2, 7), ('or', 4, 5), ('or', 3, 10), ('and', 1, 9), ('and', 0, 12), ('or', 6, 11), ('and', 13, 15), ('or', 14, 16)] OUT [17]); certificate m=11 K=8 builds (K=8 kernel search fine); PR 120722.
- L-meta-115153 (mono7 twin, table 317524098861467476083601770746426214592): mono S=11 SAT (SAT [('and', 4, 5), ('and', 0, 3), ('and', 5, 8), ('and', 6, 9), ('or', 7, 8), ('or', 1, 10), ('and', 0, 4), ('and', 3, 11), ('or', 2, 14), ('or', 12, 13), ('and', 15, 16)] OUT [17]); certificate m=11 K=8 builds; PR 120885.
- 17:04Z L-meta-18723 released missing_lemma (gate elimination research lemma, held 20 min).
- L-meta-114818 (mono7 twin, table 312082531822700054286692293661384280200): mono S=11 SAT (SAT [('or', 0, 3), ('and', 2, 6), ('and', 0, 3), ('and', 1, 7), ('or', 4, 10), ('or', 1, 9), ('and', 2, 5), ('or', 0, 8), ('and', 11, 14), ('or', 13, 15), ('and', 12, 16)] OUT [17]); certificate m=11 K=8 builds; PR 121119.
- L-meta-114394 (mono7 twin, table 311915118258684436159860757629581691016): mono S=11 SAT (SAT [('and', 3, 4), ('and', 2, 7), ('and', 3, 5), ('and', 0, 6), ('and', 5, 8), ('or', 7, 9), ('or', 0, 11), ('or', 2, 12), ('and', 10, 14), ('or', 1, 15), ('and', 13, 16)] OUT [17]); certificate m=11 K=8 builds; PR 121339.
- L-meta-115314 (mono7 twin, table 312248687857232732670311404507597170688): mono S=11 SAT (SAT [('or', 2, 4), ('and', 1, 2), ('and', 2, 6), ('or', 1, 7), ('or', 0, 8), ('or', 3, 9), ('or', 3, 5), ('and', 11, 13), ('or', 1, 12), ('and', 14, 15), ('and', 10, 16)] OUT [17]); certificate m=11 K=8 builds; PR 121464.
- L-meta-114519 (mono7 twin, table 311925502872208555890876434628861274280): mono S=11 SAT (SAT [('and', 2, 4), ('and', 1, 7), ('and', 3, 8), ('and', 4, 5), ('or', 1, 2), ('or', 5, 6), ('and', 3, 12), ('or', 10, 13), ('or', 0, 9), ('or', 11, 14), ('and', 15, 16)] OUT [17]); certificate m=11 K=8 builds; PR 121619.
- L-meta-114798 (mono7 twin, table 312082531822689435898081608400644341760): mono S=11 SAT (SAT [('and', 2, 5), ('and', 1, 2), ('and', 0, 5), ('and', 0, 3), ('or', 3, 6), ('and', 7, 11), ('or', 8, 10), ('and', 1, 9), ('or', 4, 12), ('and', 13, 15), ('or', 14, 16)] OUT [17]); certificate m=11 K=8 builds; PR 121745.
- L-meta-25014: layered_sat 15 6 and 17 5 both timed out at 1800 s (17:16Z) with no answer; rect_prod_ls best 28.
  Released out_of_time 17:39Z (run reached 10 results).
## Run outcome: 10 results (all mono7 positive twins, PRs 120340 120354 120467 120722 120885 121119 121339 121464 121619 121745).
