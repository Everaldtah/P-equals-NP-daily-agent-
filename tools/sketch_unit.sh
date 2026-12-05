#!/bin/bash
# sketch_unit.sh UNIT WORKDIR: for "n-input table T has a fan-in-two AND/OR/NOT circuit of at most k gates" units whose
# desk SKETCH lists a circuit ("NOT(5), AND(6,4), ..."): parse the sketch + statement from .pnp/UNIT.json, verify the table
# and write the proof with emit_hcs_table.py (import Mathlib dropped: imports = PEqualNP.Defs only), build with
# lake env lean, then submit with submit_one.sh. Prints PR_URL or FAILED.
U="$1"; D="$2"; uid="${U//-/_}"; F=/home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
R=/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-
mkdir -p "$D"
ARGS=$(python3 - "$F/.pnp/$U.json" <<'PY'
import json, re, sys
g = json.load(open(sys.argv[1]))['gap']
m = re.search(r'HasCircuitSize (\d+) \(fun x : Fin \d+ → Bool => \((\d+) : ℕ\)\.testBit \(PEqualNP\.MetaComplexity\.tableIndex x\)\) (\d+)$', g['statement'])
gates = re.findall(r'(AND|OR|NOT)\((\d+)(?:,\s*(\d+))?\)', g['sketch'].split(':', 1)[-1])
gl = ';'.join(' '.join([o.lower(), a] + ([b] if b else [])) for o, a, b in gates)
print(m.group(1), m.group(2), m.group(3), '"%s"' % gl)
PY
)
echo "ARGS $ARGS"
eval set -- $ARGS
python3 "$R/tools/emit_hcs_table.py" "$U" "$1" "$2" "$3" "$4" "$D/$uid.tmp" || { echo FAILED; exit 1; }
grep -v '^import Mathlib$' "$D/$uid.tmp" > "$D/$uid.lean"; rm "$D/$uid.tmp"
cd "$F/lean" && timeout 900 lake env lean "$D/$uid.lean" > "$D/$uid.err" 2>&1
if [ $? -ne 0 ] || grep -q "error" "$D/$uid.err"; then echo FAILED; head -n 20 "$D/$uid.err"; exit 1; fi
echo BUILT
[ "${NOSUBMIT:-0}" = 1 ] && exit 0
"$R/tools/submit_one.sh" "$U" "$D/$uid.lean" | tail -n 3
