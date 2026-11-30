# Calculations, run 2026-11-30T0000Z

## L-meta-89156 (solid refute, 48 pts)
Statement: ¬ (∀ s, HasCircuitSize 6 f s → ∃ monotone fan-in-2 AND/OR circuit of size ≤ s for f), f = 6-input table
4008241320 * 2^32 + 3934840960 (bit index Σ x_i 2^i). I.e. NOT gates save at least one gate for f.
Minterms (by hand from the table): 012 013 023 123 014 034 015 025 1245 1345.
Searches: tools/tt_exact.py (new; exact synthesis over all 64 inputs, gates AND/OR (a<b) and with MONO=0 NOT(a),
every non-output gate used), cadical153, one run per S, timeout 1500 s:
