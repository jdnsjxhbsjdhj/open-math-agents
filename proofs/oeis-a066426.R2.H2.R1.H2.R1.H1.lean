import OMAReductions.R_oeis_a066426_R2_H2_R1_H2_R1

-- Step oeis-a066426.R2.H2.R1.H2.R1.H1: vacuous: both branches of the size hypothesis need o > 10^1263, but o <= 300.

theorem OMA.solution : OMA.R_oeis_a066426_R2_H2_R1_H2_R1.H1 := by
  intro o ho _ _ _ h
  exfalso
  rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
  · have : (300 : ℕ) < 10 ^ 1263 := by decide +kernel
    omega
  · have : (300 : ℕ) < 10 ^ 1752 := by decide +kernel
    omega
