import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1_H1_R1

-- Step Erdos11.erdos_11.variants.all_odd.R2.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos11.erdos_11.variants.all_odd.R2.H2.R1.H1.R1
-- Credit: @survexman
-- H1 := ∀ n : ℕ, n ≤ 300 → Odd n → 2 ^ 24 ≤ n → n < 2 ^ 50 →     ∃ k l : ℕ, Squarefree k ∧ n = k + 2 ^ l
-- Vacuous: n ≤ 300 < 2 ^ 24.

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1_H1_R1.H1
  intro n hn _ h24 _
  norm_num at h24
  omega
