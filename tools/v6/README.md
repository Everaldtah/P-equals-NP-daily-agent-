# 6x6 (and n x n) one-a-side value units: kernel backward search (V_meta_* template)
- head.txt/pre.txt/post.txt: the merged V_meta_124706__k11.lean cut in three (template).
- v6gen.py: constants (pairs, bigNats) for table T; byte-identical to the merged file.
- v6file.py UNITNUM T k "op a b;..." out.lean [chunks] [plan.txt]: whole Lean file (witness + lower bound at K1=k-1).
- v6plan.py T K1 budget plan.txt: chunked rk section (expand_refute splits heavy roots).  NN=6 env.
- vnsearch.py / vnrange.py T K1 start step: exact Python mirror of the kernel search (NN=side, NT=1 any NOTs / 0 monotone).
  Prints per-root node counts; FOUND + chain pickle if a circuit of K1 gates exists. chain2circ.py turns it into gates.
- screen.sh T K1 nproc: run vnrange on all roots in parallel.
- Kernel replays about 150 nodes/s: a unit is feasible only if the K1=(value-1) tree is under about 60k nodes.
