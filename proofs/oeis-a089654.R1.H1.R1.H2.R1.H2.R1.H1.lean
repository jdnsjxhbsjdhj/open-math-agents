import OMAReductions.R_oeis_a089654_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a089654.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a089654.R1.H1.R1.H2.R1.H2.R1
-- H1 := ∀ n : ℕ, n ≤ 300 → 68719476773 < 2*n+1 →     306110805 ∣ 2*n+1 → RowAllPrime n → False

theorem OMA.solution : OMA.R_oeis_a089654_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n hn h2 _ _
  omega
