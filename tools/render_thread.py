#!/usr/bin/env python3
"""Turn a Claude Code stream-json transcript into a readable record of the run's calculations.

Usage:
  python3 tools/render_thread.py <transcript.jsonl> <out.md>   write logs/threads/<run>.md
  python3 tools/render_thread.py --strip <transcript.jsonl>    remove thinking and narration in place

The thread holds the calculations only, in order: every command, program and file the agent ran or
wrote, in full, and every output it got back (search results, solver answers, Lean errors, numbers),
then each session's final report. The model's thinking and its running commentary are left out.
The workflow runs both modes after each agent run.
"""
import json
import re
import sys

DROP = ("thinking", "redacted_thinking")


def fence(text, lang=""):
    """Fence text with a backtick run longer than any run inside it."""
    text = "" if text is None else str(text)
    longest = max((len(m) for m in re.findall(r"`+", text)), default=0)
    ticks = "`" * max(3, longest + 1)
    return f"{ticks}{lang}\n{text.rstrip()}\n{ticks}\n"


def result_text(content):
    if isinstance(content, str):
        return content
    parts = []
    for c in content or []:
        if isinstance(c, dict) and c.get("type") == "text":
            parts.append(c.get("text") or "")
        elif isinstance(c, dict) and c.get("type") == "image":
            parts.append("[image]")
        else:
            parts.append(json.dumps(c, ensure_ascii=False))
    return "\n".join(parts)


def tool_use(n, b):
    name = b.get("name") or "tool"
    inp = b.get("input") or {}
    if name == "Bash":
        label = inp.get("description") or "command"
        return f"#### {n}. {label}\n\n" + fence(inp.get("command"), "bash")
    if name == "Write":
        return f"#### {n}. Write `{inp.get('file_path')}`\n\n" + fence(inp.get("content"))
    if name == "Edit":
        return (f"#### {n}. Edit `{inp.get('file_path')}`\n\nReplace:\n\n" + fence(inp.get("old_string"))
                + "with:\n\n" + fence(inp.get("new_string")))
    if name == "Read":
        return f"#### {n}. Read `{inp.get('file_path')}`\n"
    return f"#### {n}. {name}\n\n" + fence(json.dumps(inp, indent=2, ensure_ascii=False), "json")


def render(path):
    out = []
    session = 0
    step = 0
    for raw in open(path, encoding="utf-8", errors="replace"):
        try:
            d = json.loads(raw)
        except ValueError:
            continue
        t = d.get("type")
        if t == "system" and d.get("subtype") == "init":
            session += 1
            out.append(f"\n## Session {session}\n")
            continue
        if t == "result":
            mins = round((d.get("duration_ms") or 0) / 60000, 1)
            out.append(f"\n### Session {session} report ({d.get('subtype')}, {d.get('num_turns')} turns, {mins} min)\n")
            if d.get("result"):
                out.append(str(d.get("result")).strip() + "\n")
            continue
        msg = d.get("message")
        if not isinstance(msg, dict) or not isinstance(msg.get("content"), list):
            continue
        for b in msg["content"]:
            if not isinstance(b, dict):
                continue
            if t == "assistant" and b.get("type") == "tool_use":
                step += 1
                out.append(tool_use(step, b))
            elif t == "user" and b.get("type") == "tool_result":
                label = "Output (error)" if b.get("is_error") else "Output"
                out.append(f"{label}:\n\n" + fence(result_text(b.get("content"))))
    name = path.replace("\\", "/").split("/")[-1]
    head = (f"# Calculations: run {name.rsplit('.', 1)[0]}\n\n"
            f"Every command, program and file of this run in full, with the output each one gave "
            f"({step} steps, {session} sessions). Made from logs/transcripts/{name} by tools/render_thread.py.\n")
    return head + "\n".join(out) + "\n"


def strip(path):
    """Drop thinking blocks and the agent's running commentary from a transcript, in place."""
    kept = []
    for raw in open(path, encoding="utf-8", errors="replace"):
        try:
            d = json.loads(raw)
        except ValueError:
            continue  # a line cut off mid-write (a checkpoint copies a live transcript): dropped, never kept raw
        msg = d.get("message")
        if d.get("type") == "assistant" and isinstance(msg, dict) and isinstance(msg.get("content"), list):
            msg["content"] = [b for b in msg["content"]
                              if not (isinstance(b, dict) and (b.get("type") in DROP or b.get("type") == "text"))]
            if not msg["content"]:
                continue
        kept.append(json.dumps(d, ensure_ascii=False) + "\n")
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        f.writelines(kept)


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "--strip":
        strip(sys.argv[2])
    elif len(sys.argv) == 3:
        md = render(sys.argv[1])
        with open(sys.argv[2], "w", encoding="utf-8", newline="\n") as f:
            f.write(md)
        print(f"{sys.argv[2]}: {len(md)} chars")
    else:
        sys.exit("usage: render_thread.py <transcript.jsonl> <out.md> | --strip <transcript.jsonl>")
