import OMAReductions.R_oeis_a082613_R1_H1_R1_H2_R1

-- Step oeis-a082613.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a082613.R1.H1.R1.H2.R1
-- Credit: @Stewasev
-- H2 := ∀ n P : ℕ, 300 < n → 40 < n → n ≤ 60 → 0 < P → P < 21 ^ n → IsDecimalPalindrome P → 3 ^ n ∣ P →     ∃ y : ℕ, 0 < y ∧ IsDecimalPalindrome y ∧ 2 ^ n ∣ y ∧ y ≤ P

theorem OMA.solution : OMA.R_oeis_a082613_R1_H1_R1_H2_R1.H2 := by
  intro _ _ h1 _ h2
  omega

