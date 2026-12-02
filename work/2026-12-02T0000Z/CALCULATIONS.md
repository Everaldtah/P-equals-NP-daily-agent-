# Calculations, run 2026-12-02T0000Z

## L-meta-124683 (hard value, 131 pts)
Statement: least k (<= 15) such that some fan-in-2 AND/OR/NOT circuit with <= 1 NOT, reading back over 12 inputs,
of size <= k represents the 6x6 one-a-side table 1567445865, and every such circuit has size >= k.
Table (row i = x_i, column j = y_j, bit 6i+j):
  100101 / 101100 / 101010 / 110110 / 101110 / 100000   (18 ones, 18 zeros; column 0 all ones)
- Merged siblings (e.g. V_meta_124706__k11.lean) are kernel backward searches over P = (#ones)(#zeros) = 324
  (true,false) point pairs. gen/v6gen.py reproduces their constants (bigNat_0..15) byte for byte for table 2617310191.
  gen/v6file.py writes the whole file from the sibling template (table, k, witness, chunking of the root search).
- Build tests of the regenerated sibling (k=11): one decide over all ROOTS: 2:10, max RSS 8.46 GB (over the 6.5 GB limit);
  one decide per root (14 roots): 3:21, RSS 6.53 GB; the merged file (deeper chunks): 4:59, RSS 4.44 GB.
- SAT (tools/promise_sat.py rep 6 6 1567445865 S, SYM=1): general S=10, 11 unfinished after 11 min (killed);
  S=12 general, mono 12/13/14 running.
- gen/v6search.py: exact Python mirror of the file's kernel search (kidsL/nopt/ROOTS). Checked on the sibling table 2617310191,
  K1=10: 14 roots (same as the merged file), root 6 expands to 55 children, its children 6 and 20 to 36 and 38 (same as rk1/rk2/rk3).
- gen/v6value.py 1567445865 11: 39 roots, all False (32079 nodes, ~10 s): no circuit of <= 11 gates (any number of NOTs). Value >= 12.
- 00:35Z SAT runs killed (the mirror search replaces them; mono 12/13/14 gave nothing in 20-28 min).
