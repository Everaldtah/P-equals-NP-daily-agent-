#!/bin/bash
# finish.sh UNIT T K "gates" OUTDIR : 6-input exact-size VALUE unit -> pnp.sh value, gefile.py (GE_PB=1, env GE_PB5 passed
# through), copy into the fork, pnp.sh check, pnp.sh submit (other untracked skeletons moved aside meanwhile).
# Prints PR_URL <url> or the failure. Needs the fork at ../pequalnp-proofs and the lease held.
set -u
U="$1"; T="$2"; K="$3"; G="$4"; D="$5"; NUM="${U##*-}"
HERE=$(cd "$(dirname "$0")" && pwd)
F=/home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
export PNP_MODEL=claude-opus-5-5
mkdir -p "$D"; OUT="$D/V_meta_${NUM}__k${K}.lean"
GE_PB=1 python3 "$HERE/gefile.py" "$NUM" 6 "$T" "$K" "$G" "$OUT" 4 "$D" 2>&1 | grep -v "^level" | tail -n 3
[ -s "$OUT" ] || { echo "NO FILE"; exit 1; }
cd "$F" || exit 1
git checkout -q main
tools/pnp.sh value "$U" "$K" 2>&1 | tail -n 2
REL=$(python3 -c "import json;print(json.load(open('.pnp/$U.json'))['gap']['file'])")
echo "file $REL"
ST=$(mktemp -d)
for f in $(git status --porcelain | awk '$1=="??"{print $2}' | grep '^lean/' | grep -v "^$REL\$"); do mv "$f" "$ST/"; done
cp "$OUT" "$REL"
( time tools/pnp.sh check "$U" ) 2>&1 | tail -n 6
timeout 900 tools/pnp.sh submit "$U" > "$D/submit.log" 2>&1
grep -i "pull/[0-9]\|submitted\|refused\|not submitted\|error\|aborted" "$D/submit.log" | grep -v "gh event" | head -n 5
url=$(grep -o "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]*" "$D/submit.log" | head -n 1)
echo "PR_URL ${url:-NONE}"
git checkout -q main
for f in "$ST"/*; do [ -e "$f" ] && mv "$f" lean/PEqualNP/Outside/; done
rmdir "$ST" 2>/dev/null
