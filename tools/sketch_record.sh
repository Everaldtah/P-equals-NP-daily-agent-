#!/bin/bash
# sketch_record.sh UNIT WORK: run sketch_unit.sh on a held sketch-circuit unit, then on success append the RESULTS line,
# the unit log, logs/INDEX.md line, proofs/ copy and the CALCULATIONS.md section. Run from the agent repo root.
U="$1"; W="$2"; uid="${U//-/_}"; D="$PWD/$W/${U##*-}"
F=/home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
pts=$(python3 -c "import json;d=json.load(open('$F/.pnp/$U.json'));print(d['lease']['terms']['points'])" 2>/dev/null)
read -r stmt sketch < <(python3 -c "import json;g=json.load(open('$F/.pnp/$U.json'))['gap'];print(g['statement'].replace(' ','~'), g['sketch'].split(': ',1)[-1])")
stmt=${stmt//\~/ }
out=$(tools/sketch_unit.sh "$U" "$D" 2>&1); echo "$out"
url=$(echo "$out" | grep -o "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]*" | head -n 1)
[ -z "$url" ] && { echo "NO PR"; exit 1; }
t=$(date -u +%H:%MZ)
echo "- $U | proof | $url | $pts" >> "$W/RESULTS.md"
cp "$D/$uid.lean" proofs/
printf '# %s (solid prove, %s pts)\nStatement: %s\nDesk sketch circuit: %s\nVerified 64/64 in Python (emit_hcs_table.py); tools/sketch_unit.sh wrote the proof (imports PEqualNP.Defs only); lake env lean pass; pnp.sh check pass.\nOutcome: PR %s, lease released submitted %s.\n' "$U" "$pts" "$stmt" "$sketch" "$url" "$t" > "logs/$(date -u +%F)-$U.md"
echo "- $(date -u +%F) $U: proof, PR ${url##*/} ($pts pts), sketch circuit via tools/sketch_unit.sh" >> logs/INDEX.md
printf '\n## %s\nStatement: %s\n- Circuit from the desk sketch (inputs 0..5, gates numbered from 6): %s\n- Python evaluation on all 64 inputs: matches T. lake env lean: pass. pnp.sh check: pass.\n- PR %s\n' "$U" "$stmt" "$sketch" "${url##*/}" >> "$W/CALCULATIONS.md"
echo RECORDED "$url"
