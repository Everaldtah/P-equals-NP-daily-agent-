#!/bin/bash
# Copy a finished Lean file into the fork, move other untracked skeletons aside, check, submit, restore them.
# Usage: tools/submit_one.sh <unit> <lean file>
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
timeout 900 tools/pnp.sh submit "$U" 2>&1 | grep -i "pull/[0-9]\|submitted\|refused\|not submitted\|error" | grep -v "gh event"
git checkout -q main
for f in "$ST"/*; do [ -e "$f" ] && mv "$f" lean/PEqualNP/Outside/; done
rmdir "$ST"
