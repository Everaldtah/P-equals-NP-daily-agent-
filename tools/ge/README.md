# tools/ge: six-input exact-size VALUE units ("... at most VALUE gates, and none smaller", HasCircuitSize 6)
- synth.py n T S [solver]: exact synthesis, symmetry broken; env FAN1="i:and,j:or" adds the sound fanout-1 constraints.
- gelib.py n T LEAF: gate-elimination lower bound B (size_ge_add_one/two_of_restrict) with exact leaves of arity <= LEAF;
  env GE_CAP=4:7 caps 4-input leaves at 7 (what LRAT can certify within 512 KiB). exact_cache.json caches exact sizes.
- gefile.py NUM n T k "gates" out.lean LEAF DIR: Lean file (template merged V_meta_100071__k9 + LRAT leaves via
  ../gennot_tt.py, cadical, fork notes/data/lrat-link/genrow.py --not). Needs cadical in PATH (tools/build_cadical.sh).
- auto.py NUM T DIR: everything: certifiable bound b, exact-leaf bound check, FAN1 synth at S=b, file if SAT.
- leafdb.py / leafdb.json, vdb.txt, vdb_match.py: merged lower-bound theorems by (n, table); match up to input permutation.
