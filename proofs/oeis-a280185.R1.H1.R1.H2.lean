import OMAReductions.R_oeis_a280185_R1_H1_R1

-- Step oeis-a280185.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a280185.R1.H1.R1
-- Credit: @derek1403
-- The reduction file already proves this bound as window_length, from the growth estimate
-- fib n < 10 ^ (3 n / 14 + 1).

theorem OMA.solution : OMA.R_oeis_a280185_R1_H1_R1.H2 :=
  OMA.R_oeis_a280185_R1_H1_R1.window_length
