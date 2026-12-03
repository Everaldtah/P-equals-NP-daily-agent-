# L-meta-19222 hand analysis
- Under the promise (one row r_i, one col c_j), crown edge (i != j, same block) = TH2(u_0..u_3) of the block with
  u_i = r_i OR c_i. TH2 of 4 = (a|b)(c|d) | (a|c)(b|d): 7 gates; + 4 u's = 11 per crown; 4 crowns + 3 ORs = 47.
- A product (X)(Y) with X = R_X u C_X, Y = R_Y u C_Y covers R_X x C_Y u R_Y x C_X (needs R_X n R_Y = C_X n C_Y = empty).
  Mixed products X = A-rows P u B-cols Q', Y = A-cols P' u B-rows Q cover P x P' (crown A) and Q x Q' (crown B), no cross pairs.
- Desk: 43 = two 21-gate two-crown circuits + 1 OR. Target 42: e.g. a 20-gate two-crown circuit.
- SAT: promise_sat.py rep 4 4 31710 9 (one crown): unfinished in 100 s (machine loaded). rep 8 8 8120219788758420750 20: started 02:03Z.
