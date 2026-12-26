import OMAReductions.R_oeis_a284147_R1_H2_R1

-- Step oeis-a284147.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a284147.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ n : ℕ, 1 < s^[3] n → n ≤ (s^[3] n)^8

theorem OMA.solution : OMA.R_oeis_a284147_R1_H2_R1.H1 :=
  OMA.R_oeis_a284147_R1_H2_R1.cutoff
