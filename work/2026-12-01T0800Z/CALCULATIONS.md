# Calculations, run 2026-12-01T0800Z

- 08:05Z: setup done (clone 1.5 min, pnp.sh setup 2 min). `tools/pnp.sh next --level solid --kind prove`:
  "Handing out new steps is paused while the queue of submitted proofs is checked and merged ... ask again in about 1800 seconds".
  Polling every 240 s with work/2026-12-01T0800Z/poll.sh (answers in poll.log).
- 08:09Z-10:30Z: 34 polls of `tools/pnp.sh next` (every 240 s), every answer the same "paused while the queue of submitted
  proofs is checked and merged ... ask again in about 1800 seconds". No unit taken, no calculation run. Poller stopped 10:31Z.
- Side check: run 14's PRs: L-meta-115491 merged; 9 others (120354 ... 121745) still open in the queue.
