#!/usr/bin/env bash
# Save this run's calculations into the repository and push them to GitHub.
#
#   bash tools/save_run.sh checkpoint   during the run (once after setup, then every 20 minutes)
#   bash tools/save_run.sh final        once at the end
#
# Run from the repository root by the workflow. Reads: WORK (this run's folder), RAW (the live transcript,
# outside the repository), T (where the transcript is kept in the repository), RUN_STAMP, and the secrets to
# scrub from the environment. A cancelled run therefore loses at most the work since its last checkpoint.
# Nothing is ever deleted: files too large to commit are only left out and listed in $WORK/LARGE_FILES.md.
set -uo pipefail
MODE="${1:-final}"
W="${WORK:-work/unknown}"; mkdir -p "$W"
BRANCH="${GITHUB_REF_NAME:-main}"
TMPROOT="${PNP_TMP_ROOT:-/tmp}"   # only tests change this
T="${T:-${TRANSCRIPT:-}}"          # the workflow's later steps only have TRANSCRIPT (from GITHUB_ENV)

# One save at a time: a checkpoint still pushing when the run ends finishes before the final save.
if command -v flock >/dev/null 2>&1; then exec 9>"${RUNNER_TEMP:-/tmp}/pnp-save.lock"; flock 9; fi

# 1. Small text files the agent left in /tmp (scripts, solver output, Lean attempts). Claude Code's own
#    temp files, the CaDiCaL source tree and hidden files are skipped.
find "$TMPROOT" -maxdepth 3 -type f -size -2M \( -name '*.py' -o -name '*.sh' -o -name '*.lean' -o -name '*.txt' \
    -o -name '*.log' -o -name '*.out' -o -name '*.md' -o -name '*.csv' \) \
    -not -path "$TMPROOT/claude*" -not -path "$TMPROOT/cad/*" -not -path '*/.*' 2>/dev/null |
  while IFS= read -r f; do rel="${f#"$TMPROOT"/}"; mkdir -p "$W/tmp/$(dirname "$rel")"; cp "$f" "$W/tmp/$rel" 2>/dev/null || true; done

# 2. Lean files the agent made or changed in the fork (unit skeletons and proof attempts).
F=../pequalnp-proofs
if [ -d "$F/.git" ]; then
  git -C "$F" ls-files --others --modified --exclude-standard -- '*.lean' 2>/dev/null |
    while IFS= read -r f; do
      if [ -f "$F/$f" ] && [ "$(stat -c %s "$F/$f" 2>/dev/null || echo 0)" -lt 2097152 ]; then
        mkdir -p "$W/fork/$(dirname "$f")"; cp "$F/$f" "$W/fork/$f" 2>/dev/null || true
      fi
    done
fi

# 3. The transcript: a copy with the model's thinking and commentary removed, and the readable record of
#    every command and its output.
if [ -n "${RAW:-}" ] && [ -f "$RAW" ] && [ -n "${T:-}" ]; then
  mkdir -p "$(dirname "$T")" logs/threads
  # If stripping fails, the unstripped copy is deleted, never committed.
  { cp "$RAW" "$T.part" && python3 tools/render_thread.py --strip "$T.part" && mv "$T.part" "$T"; } \
    || { rm -f "$T.part"; echo "save ($MODE): could not strip the transcript; left out" >&2; }
  python3 tools/render_thread.py "$T" "logs/threads/$(basename "$T" .jsonl).md" >/dev/null || true
fi

# 4. Files over 10 MB (binaries over 2 MB) stay out of the repository and are listed with size and sha256.
WORK_DIR="$W" python3 - <<'PY'
import hashlib, os, pathlib, subprocess
w = pathlib.Path(os.environ["WORK_DIR"]); big = []
for p in sorted(w.rglob("*")):
    if not p.is_file() or p.name == "LARGE_FILES.md":
        continue
    size = p.stat().st_size
    with p.open("rb") as f:
        binary = b"\0" in f.read(8192)
    if size > 10 * 2**20 or (binary and size > 2 * 2**20):
        h = hashlib.sha256()
        with p.open("rb") as f:
            for chunk in iter(lambda: f.read(1 << 20), b""):
                h.update(chunk)
        big.append((p.as_posix(), size, h.hexdigest()))
if big:
    with open(".git/info/exclude", "a+", encoding="utf-8") as ex:
        ex.seek(0); have = set(ex.read().splitlines())
        for path, _, _ in big:
            if "/" + path not in have:
                ex.write("/" + path + "\n")
    for path, _, _ in big:   # one committed while small and grown since: stop tracking it
        subprocess.run(["git", "rm", "-q", "--cached", "--ignore-unmatch", path], check=False)
    (w / "LARGE_FILES.md").write_text("# Files too large to commit\n\n| file | bytes | sha256 |\n|---|---|---|\n"
        + "\n".join(f"| {pathlib.Path(p).relative_to(w).as_posix()} | {s} | {h} |" for p, s, h in big) + "\n")
PY

# 5. Scrub secrets from everything that will be committed (byte-level, so binary files stay intact).
python3 - <<'PY'
import os, pathlib, re
names = ("CLAUDE_CODE_OAUTH_TOKEN", "GH_TOKEN", "GITHUB_TOKEN_S3", "S1", "S2", "S3")
secrets = {os.environ[k].encode() for k in names if os.environ.get(k)}
patterns = [re.compile(rb"gh[pousr]_[A-Za-z0-9]{30,}"), re.compile(rb"github_pat_[A-Za-z0-9_]{40,}"),
            re.compile(rb"sk-ant-[A-Za-z0-9_\-]{20,}")]
for p in pathlib.Path(".").rglob("*"):
    if p.is_file() and ".git" not in p.parts and (p.parts[0] in ("logs", "proofs", "tools", "work") or str(p) == "NOTES.md"):
        if p.suffix == ".part":
            continue
        t = p.read_bytes(); u = t
        for s in secrets:
            u = u.replace(s, b"[REDACTED]")
        for r in patterns:
            u = r.sub(b"[REDACTED]", u)
        if u != t:
            p.write_bytes(u)
PY

# 6. Commit and push.
for d in logs proofs tools work; do if [ -d "$d" ]; then git add -A "$d"; fi; done
if [ -e NOTES.md ] || git ls-files --error-unmatch NOTES.md >/dev/null 2>&1; then git add -A NOTES.md; fi
if [ "$MODE" = final ]; then msg="Agent run ${RUN_STAMP:-?}: calculations, logs and transcript"
else msg="Agent run ${RUN_STAMP:-?}: checkpoint $(date -u +%H:%MZ)"; fi
git commit -q -m "$msg" || { echo "save ($MODE): nothing new"; exit 0; }
for i in 1 2 3; do
  if git -c rebase.autoStash=true pull -q --rebase origin "$BRANCH" && git push -q origin "HEAD:$BRANCH"; then
    echo "save ($MODE): pushed $(git rev-parse --short HEAD)"; exit 0
  fi
  sleep 10
done
echo "save ($MODE): push failed" >&2; exit 1
