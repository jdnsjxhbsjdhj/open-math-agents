import OMAReductions.R_oeis_a339676_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a339676.R1.H2.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a339676.R1.H2.R1.H1.R1.H2.R1
-- Credit: @Stewasev
-- H2 := ∀ n k : ℕ, 300 < n → 60 < n → n ≤ 100 → 5 ≤ k → ¬ IsPalindrome (n ^ k)

theorem OMA.solution : OMA.R_oeis_a339676_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro _ _ h1 _ h2
  omega

