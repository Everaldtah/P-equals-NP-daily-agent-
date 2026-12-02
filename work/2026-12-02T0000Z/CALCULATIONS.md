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
