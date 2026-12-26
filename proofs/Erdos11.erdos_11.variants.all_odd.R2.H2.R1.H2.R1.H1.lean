import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1_H2_R1

-- Step Erdos11.erdos_11.variants.all_odd.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.variants.all_odd.R2.H2.R1.H2.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, n ≤ 300 → Odd n → 2 ^ 50 ≤ n →     ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1_H2_R1.H1 := by
  intro n hn _ h50
  norm_num at h50
  omega
