# Calculations, run 2026-12-05T0800Z

## L-meta-154016
Statement: HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335615811498 : ℕ).testBit (tableIndex x)) 6.
- Circuit from the desk sketch (inputs 0..5, gates 6..11): 6=NOT(5), 7=AND(6,4), 8=AND(6,7), 9=AND(8,1), 10=OR(0,3), 11=OR(10,9).
- Python evaluation on all 64 inputs (tools/emit_hcs_table.py): matches T bit for bit.
- `tools/sketch_unit.sh L-meta-154016 work/2026-12-05T0800Z/154016`: lake env lean pass (2.8 s); pnp.sh check pass.
- PR 199483.

## L-meta-154051
Statement: PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072853905407 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6
- Circuit from the desk sketch (inputs 0..5, gates numbered from 6): AND(0,2), OR(4,6), AND(7,3), NOT(8), OR(9,5), OR(10,1).
- Python evaluation on all 64 inputs: matches T. lake env lean: pass. pnp.sh check: pass.
- PR 199629

## L-meta-153486
Statement: PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196766167431927280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6
- Circuit from the desk sketch (inputs 0..5, gates numbered from 6): OR(5,2), AND(3,0), OR(3,6), AND(8,7), NOT(9), AND(10,8).
- Python evaluation on all 64 inputs: matches T. lake env lean: pass. pnp.sh check: pass.
- PR 199730

## L-lib-25034
Statement: list colouring exists when every list is longer than the degree (Fin n graph as symmetric loopless Bool adj).
- Hand argument: induction on the coloured set S; at a new vertex a, at most deg a < |L a| colours are used by its
  neighbours, so one colour in L a is free; loops excluded so a is not its own neighbour.
- Lean: work/2026-12-05T0800Z/25034/L_lib_25034.lean, lake env lean pass (1.6 s), pnp.sh check pass. PR 199842.

## L-meta-153244
Statement: PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446654665375328938 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6
- Circuit from the desk sketch (inputs 0..5, gates numbered from 6): OR(0,2), NOT(6), AND(1,5), AND(7,8), OR(4,9), OR(10,0).
- Python evaluation on all 64 inputs: matches T. lake env lean: pass. pnp.sh check: pass.
- PR 199915

## L-meta-152992
Statement: PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072564226987 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7
- Circuit from the desk sketch (inputs 0..5, gates numbered from 6): OR(3,4), NOT(6), AND(7,2), OR(8,1), NOT(9), OR(5,10), OR(11,0).
- Python evaluation on all 64 inputs: matches T. lake env lean: pass. pnp.sh check: pass.
- PR 200053

## L-meta-154440
Statement: PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5497558142720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6
- Circuit from the desk sketch (inputs 0..5, gates numbered from 6): OR(5,2), AND(0,6), OR(4,7), OR(8,2), NOT(9), AND(10,3).
- Python evaluation on all 64 inputs: matches T. lake env lean: pass. pnp.sh check: pass.
- PR 200183

## L-meta-153779
Statement: PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18420003541551722400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6
- Circuit from the desk sketch (inputs 0..5, gates numbered from 6): AND(0,2), OR(3,6), NOT(2), OR(5,6), OR(8,9), AND(7,10).
- Python evaluation on all 64 inputs: matches T. lake env lean: pass. pnp.sh check: pass.
- PR 200257

## L-meta-154184
Statement: PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574445312302907392 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5
- Circuit from the desk sketch (inputs 0..5, gates numbered from 6): OR(4,1), NOT(6), OR(7,0), AND(8,2), AND(9,5).
- Python evaluation on all 64 inputs: matches T. lake env lean: pass. pnp.sh check: pass.
- PR 200346

## L-meta-153832
Statement: PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072850570444 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5
- Circuit from the desk sketch (inputs 0..5, gates numbered from 6): NOT(4), AND(6,3), AND(2,7), OR(8,5), OR(9,1).
- Python evaluation on all 64 inputs: matches T. lake env lean: pass. pnp.sh check: pass.
- PR 200396
