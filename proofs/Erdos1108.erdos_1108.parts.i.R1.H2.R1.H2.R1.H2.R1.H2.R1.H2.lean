import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1108.erdos_1108.parts.i.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1108.erdos_1108.parts.i.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H2 := ∀ p : ℕ, 300 < p → p.Prime → 11 ≤ p → p ≤ 29 →     Set.Finite {m : ℕ | 10^18 ≤ m ∧ (17 ≤ p → 10^21 ≤ m) ∧ 2 ∣ m ∧       m^p % (12 : ℕ).factorial = 39922688 ∧       ∀ j : ℕ, 12 ≤ j → m^p / j.factorial % (j+1) ≤ 1}

theorem OMA.solution : OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro p hpLarge _ _ hpSmall
  omega

