#!/bin/bash
# decide_unit.sh UNIT WORKDIR: for closed-computation units (colour/bead counts etc.): replace `sorry` in the skeleton by
# `decide +kernel`, build it with lake env lean (timeout 600 s), and if it passes copy it to WORKDIR and submit with
# tools/submit_one.sh. Prints PR_URL or FAILED (then look at WORKDIR/<uid>.err: a false statement fails to decide).
U="$1"; D="$2"; uid="${U//-/_}"; F=/home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
mkdir -p "$D"; cp "$F/lean/PEqualNP/Outside/$uid.lean" "$D/skeleton.lean"
sed 's/^  sorry$/  decide +kernel/' "$D/skeleton.lean" > "$D/$uid.lean"
cd "$F/lean" && timeout 600 lake env lean "$D/$uid.lean" > "$D/$uid.err" 2>&1
if [ $? -ne 0 ] || grep -q "error" "$D/$uid.err"; then echo FAILED; cat "$D/$uid.err" | head -n 20; exit 1; fi
/home/runner/work/P-equals-NP-daily-agent-/P-equals-NP-daily-agent-/tools/submit_one.sh "$U" "$D/$uid.lean" | tail -n 3
