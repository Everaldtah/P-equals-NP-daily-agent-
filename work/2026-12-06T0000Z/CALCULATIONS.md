# Calculations, run 2026-12-06T0000Z

- 00:08Z setup done (clone 3 min, pnp.sh setup 2 min, lake build PEqualNP.Defs pass).
- 00:08Z pnp.sh next: desk paused (merge queue), retry 1800 s. Poller work/2026-12-06T0000Z/poll.sh polls every 300 s (poll.log).
- 00:08Z-02:29Z: 30 polls of `tools/pnp.sh next` (every ~300 s, poll.log); every answer was "no unit right now; ask again in about 1800 seconds" (desk paused while the merge queue is checked).
- 02:30Z poller stopped for the pause. No unit taken, no calculation, no result. RESULTS.md: 0 lines.
