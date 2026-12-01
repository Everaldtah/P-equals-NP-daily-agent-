#!/bin/bash
# Copy a finished Lean file into the fork, move other untracked skeletons aside, check, submit, restore them.
# If pnp.sh submit pushes but `gh pr create` fails ("must first push"), creates the PR with --head and releases submitted.
# Usage: tools/submit_one.sh <unit> <lean file>      Prints PR_URL <url> on success.
set -u
U="$1"; SRC="$2"; uid="${U//-/_}"
F=/home/runner/work/P-equals-NP-daily-agent-/pequalnp-proofs
cd "$F" || exit 1
export PNP_MODEL=claude-opus-5-5
git checkout -q main
ST=$(mktemp -d)
for f in $(git status --porcelain | awk '$1=="??"{print $2}' | grep '^lean/' | grep -v "/$uid.lean\$"); do mv "$f" "$ST/"; done
cp "$SRC" "lean/PEqualNP/Outside/$uid.lean"
tools/pnp.sh check "$U" 2>&1 | tail -n 2
timeout 900 tools/pnp.sh submit "$U" > "$ST/submit.log" 2>&1
grep -i "pull/[0-9]\|submitted\|refused\|not submitted\|error\|aborted" "$ST/submit.log" | grep -v "gh event"
url=$(grep -o "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]*" "$ST/submit.log" | head -n 1)
if [ -z "$url" ] && git ls-remote --exit-code origin "$U" > /dev/null 2>&1; then
  L=$(python3 -c "import json;print(json.load(open('.pnp/$U.json'))['lease']['id'])")
  tools/pnp.sh beat "$U" 2>&1 | tail -n 1
  gh pr create --repo open-goat/pequalnp-proofs --head "Everaldtah:$U" --base main --title "$U" --body "Lease: $L" > "$ST/pr.log" 2>&1
  url=$(grep -o "https://github.com/open-goat/pequalnp-proofs/pull/[0-9]*" "$ST/pr.log" | head -n 1)
  [ -n "$url" ] && tools/pnp.sh release "$U" submitted 2>&1 | grep -o '"reason": "[a-z_]*"'
fi
echo "PR_URL ${url:-NONE}"
git checkout -q main
rm -f "$ST/submit.log" "$ST/pr.log"
for f in "$ST"/*; do [ -e "$f" ] && mv "$f" lean/PEqualNP/Outside/; done
rmdir "$ST"
