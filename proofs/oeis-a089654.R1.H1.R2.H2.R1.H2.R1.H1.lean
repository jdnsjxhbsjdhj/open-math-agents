import OMAReductions.R_oeis_a089654_R1_H1_R2_H2_R1_H2_R1

-- Step oeis-a089654.R1.H1.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a089654.R1.H1.R2.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, 19 ≤ n → n ≤ 319 → RowAllPrime n → (2*n+1) % 58389717721335 = 0 →     2^60+61 < 2*n+1 → False

theorem OMA.solution : OMA.R_oeis_a089654_R1_H1_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a089654_R1_H1_R2_H2_R1_H2_R1.H1
  intro n _ h _ hm h2
  clear hm
  have h4 : 2*n+1 ≤ 639 := by clear h2; omega
  exact absurd h2 (not_lt.mpr (le_trans h4 (by norm_num)))
