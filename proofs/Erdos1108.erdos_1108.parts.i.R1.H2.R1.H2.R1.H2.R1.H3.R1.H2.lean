import OMAReductions.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H3_R1

-- Step Erdos1108.erdos_1108.parts.i.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction Erdos1108.erdos_1108.parts.i.R1.H2.R1.H2.R1.H2.R1.H3.R1
-- Credit: @huurou
-- H2 := ∀ p : ℕ, 300 < p → p.Prime → 31 ≤ p → p ≤ 126 →     Set.Finite {m : ℕ | 10^24 ≤ m % 122529844256906551386796875 ∧ 2 ∣ m ∧       m^p % (32 : ℕ).factorial = 8222849559180206894479229780492288 ∧       ∀ j : ℕ, 32 ≤ j → m^p / j.factorial % (j+1) ≤ 1}

theorem OMA.solution : OMA.R_Erdos1108_erdos_1108_parts_i_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro p hLower _ _ hUpper
  omega
