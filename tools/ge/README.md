# tools/ge: six-input exact-size VALUE units ("... at most VALUE gates, and none smaller", HasCircuitSize 6)
- synth.py n T S [solver]: exact synthesis, symmetry broken; env FAN1="i:and,j:or" adds the sound fanout-1 constraints.
- gelib.py n T LEAF: gate-elimination lower bound B (size_ge_add_one/two_of_restrict) with exact leaves of arity <= LEAF;
  env GE_CAP=4:7 caps 4-input leaves at 7 (what LRAT can certify within 512 KiB). exact_cache.json caches exact sizes.
- gefile.py NUM n T k "gates" out.lean LEAF DIR: Lean file (template merged V_meta_100071__k9 + LRAT leaves via
  ../gennot_tt.py, cadical, fork notes/data/lrat-link/genrow.py --not). Needs cadical in PATH (tools/build_cadical.sh).
- auto.py NUM T DIR: everything: certifiable bound b, exact-leaf bound check, FAN1 synth at S=b, file if SAT.
- leafdb.py / leafdb.json, vdb.txt, vdb_match.py: merged lower-bound theorems by (n, table); match up to input permutation.
- pbgen.py n T val out.lean: PB leaf (kernel exhaustive search, format of merged V_meta_125689__k10 PB.prove_base) proving
  every circuit for T has >= val gates; needs all inputs essential. 4-input val 8: ~90 KB file incl. 70 KB generic, 40 s;
  val 9: 208 KB, 6.4 min (loaded machine). Library: pbgen.generic(ns), pbgen.leaf(n, T, val, name).
- gefile.py with env GE_PB=1 (and no GE_CAP): 4-input leaves become PB leaves (exact values up to 9), so the certifiable
  bound = the exact-leaf bound. Tested end to end on a 5-input function (V_meta_99999__k9 test, 74 s).
- gedb.py T: bound with merged theorems (leafdb.json, refreshed by leafdb.py from a grep of the fork) as leaves; CAP4=9 = exact leaves.
- autox.py T [S]: exact-leaf bound bx, FAN1 constraints, synth at bx. synth.py: env KISSAT=/tmp/kissat/build/kissat uses kissat.
- fanchk.py T V: PB-checks each 5-input restriction of a 6-input T at V (prints NEEDS>=V -> FAN1 i:or (c=0) / i:and (c=1) sound at S=V+1). Run with PB_CHECK=1. finish.sh UNIT T K "gates" DIR: value + gefile + check + submit.
