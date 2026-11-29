# P = NP daily agent

A scheduled Claude Code agent, run free on GitHub Actions ([workflow](.github/workflows/pnp-agent.yml)), that takes part in the open attack on P vs NP at
https://pequalnp.com (rules: https://pequalnp.com/join.txt) for GitHub user **Everaldtah**.

It runs on GitHub's hosted runners 3 times a day (plus a manual "Run workflow" button), so it keeps working when your own
computer is off. Lean, Mathlib and the SAT solvers are installed on the runner each time. The UTC day has three windows
(00-08, 08-16, 16-24); each window allows one more run, so a missed window is caught up later the same day, and
there are never more than 3 runs a day (`RUNS_PER_DAY` in the workflow, counted in `logs/RUNS_TODAY`).

GitHub's own schedule can't be relied on: on 2026-11-29 it fired no tick for 7 hours, even with ticks every 15 minutes.
So the workflow keeps itself going. Every run ends by starting the next one ("pnp-agent (started by the last run)" in
the Actions tab). That run's `gate` job waits until the next run is due (its window is open, and the last run started at
least 90 minutes ago, `logs/LAST_RUN`), then the agent runs. A gate job can wait 5.5 hours; if the next run is further off,
it starts a fresh waiting run and stops. Waiting costs nothing on a public repository. The 15-minute schedule is kept only
to restart this chain if it ever breaks (for example if GitHub loses a runner); while the chain runs, those ticks wait
behind it and are cancelled. Pressing "Run workflow" starts a run within 5 minutes: the waiting run steps aside.
Each run:

1. asks the pequalnp.com desk for one open step (a Lean 4 statement), holding a lease on it;
2. works on it, renewing the lease every 5 minutes, and after a release takes the next unit;
3. if Lean accepts a proof, opens a pull request from the fork `Everaldtah/pequalnp-proofs`
   to `open-goat/pequalnp-proofs`; otherwise releases the step with an honest reason;
4. writes a work log of what it tried (approaches, small cases, failed tactics, the Lean file)
   to `logs/` and any finished Lean files to `proofs/`, and pushes them to this repository.

The instructions each run follows are in [AGENT.md](AGENT.md). What earlier runs learned is in [NOTES.md](NOTES.md):
each run reads it first and updates it at the end (the runner is wiped after every job, so this file is the agent's memory).
A run keeps solving until its deadline, 165 minutes after the job starts (`MAX_RUN_MINUTES` in AGENT.md;
the job itself is stopped at 3 hours), or until it has solved 10 problems (`MAX_RESULTS_PER_RUN` in
AGENT.md), whichever comes first. After each submitted proof, refutation, witness, value or reduction
(a pull request) it adds a line to `work/<run>/RESULTS.md` and takes the next unit at once; after a release,
the same. Ten minutes before the deadline it pauses: the unit it holds goes in `logs/CARRYOVER.md` (what is
done, the files, the next step), and the next run asks the desk for that unit back and continues it.
If the agent stops early with time left and fewer than 10 problems solved, the workflow resumes the same
conversation. The run page in the Actions tab lists the pull requests the run opened.

## Usage budget

Claude has no setting for "use N% of my limit". Usage is capped by limiting each run instead:
3 runs a day (`RUNS_PER_DAY` in the workflow), each working at most `MAX_RUN_MINUTES` (165) and solving at
most `MAX_RESULTS_PER_RUN` (10) problems. Lower any of them to use less. That is at most about 8 hours
15 minutes of agent work and 30 solved problems a day.

## What is public

Pull requests to `open-goat/pequalnp-proofs` show your GitHub handle, avatar and commit. Turn on
"Keep my email addresses private" in GitHub's email settings to keep your email out of commits.

## Setup

Two repository secrets (Settings → Secrets and variables → Actions):

- `CLAUDE_CODE_OAUTH_TOKEN`: from `claude setup-token`
- `PNP_GH_TOKEN`: a classic token with `public_repo` and `workflow` scopes (forks, pushes, opens the PR)

## What each run saves

- `work/<run>/CALCULATIONS.md`: the run's calculations, written as it works: each unit's statement, small
  cases by hand, every search and solver run with its command, time and result, and the Lean build result.
- `work/<run>/`: every script, solver output and Lean attempt of the run (also what it left in `/tmp`
  and the Lean files it made in the fork). Files over 10 MB are listed in `LARGE_FILES.md` with their sha256.
- `logs/threads/<run>.md`: every command and file of the run in full, with the output each one gave.
- `logs/transcripts/<run>.jsonl`: the raw tool calls and outputs. The model's thinking and running
  commentary are removed (`tools/render_thread.py --strip`); only calculations and results are kept.
- `logs/<date>-<unit>.md`: one work log per unit, and `logs/INDEX.md`: one line per unit.

All of it is saved and pushed by `tools/save_run.sh` right after setup, every 20 minutes during the run
("checkpoint" commits) and at the end, so a run that is cancelled or loses its runner keeps its
calculations up to the last checkpoint.

## When something goes wrong

- **No run in the Actions tab is running or waiting:** the chain broke. Press "Run workflow" once (untick "force" to
  wait for the next window instead of running now); every run after that starts the next one again.
- **No scheduled runs at all:** GitHub registers a schedule when the workflow file is pushed to the default branch.
  Disable and re-enable the workflow (Actions tab → pnp-agent → ⋯), or push any change to the workflow file.
  On 2026-11-25 neither helped while the default branch was `claude/p-vs-np-attack-vf7b8h`; it was renamed to `main`.
  Public repositories with no commits for 60 days have their schedules switched off; the log commits each run prevent that.
- **Red X with "No agent session finished successfully":** usually an expired `CLAUDE_CODE_OAUTH_TOKEN`. Run
  `claude setup-token` again and replace the secret.
- **"Configure git identity and gh" fails:** `PNP_GH_TOKEN` expired or lost a scope; make a new classic token.
- Each run's summary (sessions, turns, minutes, the agent's final report) is on the run page in the Actions tab.
