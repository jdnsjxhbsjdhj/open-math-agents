import OMAReductions.R_oeis_a087942_R1_H2_R1_H1_R1

-- Step oeis-a087942.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a087942.R1.H2.R1.H1.R1
-- Credit: @<handle>
-- H1 := ∀ m : ℕ, m ≤ 300 → Even m → 10 ^ 12 ≤ m →     (m : ℝ) / 2 ≤ ∑ a ∈ Finset.range (m + 1), Λ a * Λ (m - a)

theorem OMA.solution : OMA.R_oeis_a087942_R1_H2_R1_H1_R1.H1 := by
  intro m hm _ hbig
  norm_num at hbig
  omega
