# Calculations, run 2026-12-01T0000Z

Setup: fork synced (gh repo sync), cloned, tools/pnp.sh setup.
Setup 00:02-00:10Z (clone 4.5 min, pnp.sh setup 1.3 min, lake build PEqualNP.Defs 2 min, cadical built in /tmp).
00:08Z `tools/pnp.sh next --level solid --kind prove` and `next`: "Handing out new steps is paused while the queue
of submitted proofs is checked and merged ... ask again in about 1800 seconds". Poller poll.sh asks every 300 s (poll.log).
Polls 00:13Z-02:33Z (27 polls, every 300 s): every answer "Handing out new steps is paused ... no unit right now".
No unit taken, no calculation run, 0 results. Poller stopped at 02:34Z.
