import OMAReductions.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1_H3_R1

-- Step oeis-a348429.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction oeis-a348429.R1.H2.R1.H1.R1.H2.R1.H3.R1
-- Credit: @Stewasev
-- H2 := ∀ m k : ℕ, 300 < m → 60 < m → m ≤ 100 → 40 < k → ¬ 10 ∣ m → ¬ IsPalindrome (m ^ k)

theorem OMA.solution : OMA.R_oeis_a348429_R1_H2_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro _ _ h1 _ h2
  omega

